#define STB_DS_IMPLEMENTATION

#include <stdio.h>
#include <err.h>
#include <stdbool.h>
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include <setjmp.h>
#include <string.h>
#include <getopt.h>

#include "stb_ds.h"

struct dmap {
    uint64_t key;
};
struct dmap *debug = NULL;

#define BOARD_MAXCELLS 256 //needs to be power of 2
#define PACK_MAXSIZE (BOARD_MAXCELLS / 8)
#define BOARD_SIZE (BOARD_MAXCELLS * 3 + 2)
#define MAX_PIECES 16
#define HASH_SIZE (1 << 13) //needs to be power of 2
#define MEM_SIZE (1 << 30)
//#define MEM_SIZE (1 << 13)
#define MAXMOVES 1024

#define BOUNDARY 999999
#define OBSTACLE 999998

#define cell(j, k) (board->cells[board->descr->ul + (j) * board->descr->width + (k)])
#define hashcode(x) (x) //TODO:

int style = 0;
bool verbose = false;
bool alt_mode = false;
jmp_buf success_point;
char scratchbuf[1024];

struct board_descr {
    int rows;
    int cols;
    int width;
    int ul;
    int lr;
    int off[BOARD_MAXCELLS]; //piece block descriptions by offsets
    int offstart[MAX_PIECES]; //start of piece in offset array
    bool alt_empty[MAX_PIECES];
};

struct board {
    struct board_descr *descr;
    int cells[BOARD_SIZE];
    int piece[BOARD_MAXCELLS]; //piece names
    int alt_piece[BOARD_MAXCELLS]; //piece names with empty pieces
    int place[BOARD_MAXCELLS]; //top-left position of block
    int bcount; //number of blocks
};

struct supermove_board {
    struct board base;
    int head[BOARD_MAXCELLS + 1];
    int link[BOARD_SIZE];
    int out[BOARD_MAXCELLS + 1];
    int olink[BOARD_SIZE];
    int in[BOARD_MAXCELLS + 1];
    int ilink[BOARD_SIZE];
};

//has to be on heap
struct solver {
    int delta[4];
    uint32_t start[PACK_MAXSIZE];
    unsigned goallen;
    uint32_t goal[PACK_MAXSIZE];
    int alt_goalcells[BOARD_SIZE];
    int alt_goalsel[BOARD_MAXCELLS + 1];
    uint32_t goalhash;
    uint64_t hash[HASH_SIZE];
    uint32_t pos[MEM_SIZE + PACK_MAXSIZE + 1]; //currently known config packets
    uint64_t cutoff;
    uint64_t curpos;
    uint64_t source;
    uint64_t newconfigs;
    uint64_t maxpos;
    uint64_t milestone[MAXMOVES];
    uint32_t shortcut;
    int distance;
};

static inline void boardover(void) {
    errx(1, "Board too big. Maximum size is %d.\n", BOARD_MAXCELLS);
}

int fill_board(struct board *b, const char *layout) {
    struct board_descr *descr = b->descr;
    bool *alt_empty = descr->alt_empty;
    for (int i = 0; i < descr->ul; ++i)
        b->cells[i] = BOUNDARY;
    for (int i = descr->ul; i <= descr->lr; ++i)
        b->cells[i] = -1;
    for (int i = descr->ul + descr->cols; i <= descr->lr; i += descr->width)
        b->cells[i] = BOUNDARY;
    for (int i = descr->lr + 1; i <= descr->lr + descr->width; ++i)
        b->cells[i] = BOUNDARY;
    b->piece[0] = 0;
    b->alt_piece[0] = 0;
    char c;
    int conflicts, bcount;
    conflicts = bcount = 0;
    int i = descr->ul;
    while ((c = *layout++) != '\n') {
        while (b->cells[i] >= 0) if (++i > descr->lr) return -1;
        int t = 0;
        if (c == '0') b->cells[i] = 0;
        else if (c >= '1' && c <= '9') t = c - '0';
        else if (c >= 'a' && c <= 'f') t = c - 'a' + 10;
        else if (c == 'x') b->cells[i] = OBSTACLE;
        else return -2;
        if (t) {
            ++bcount;
            b->piece[bcount] = t;
            b->alt_piece[bcount] = alt_empty[t] ? 0 : t;
            b->place[bcount] = i;
            b->cells[i] = bcount;
            for (int k = descr->offstart[t]; descr->off[k]; ++k) {
                int target = i + descr->off[k];
                if (target < descr->ul 
                        || target > descr->lr 
                        || b->cells[target] >= 0) ++conflicts;
                else b->cells[target] = bcount;
            }
        }
        ++i;
    }
    if (bcount == 0) return -3;
    for (; i <= descr->lr; ++i) if (b->cells[i] < 0) b->cells[i] = 0;
    b->bcount = bcount;
    return conflicts;
}

void print_board(const struct board *board) {
    int rows = board->descr->rows;
    int cols = board->descr->cols;
    for (int r = 0; ; ++r) {
        for (int c = 0; c < cols; ++c) {
            int cur = cell(r, c);
            int lft = cell(r, c - 1);
            if (cur < 0) printf(" ?");
            else if (cur < OBSTACLE) {
                char between = cur == lft && cur ? '-' : ' ';
                printf("%c%x", between, board->piece[cur]);
            } else printf("  ");
        }
        putc('\n', stdout);
        if (r == rows - 1) break;
        for (int c = 0; c < cols; ++c) {
            int cur = cell(r, c);
            int blw = cell(r + 1, c);
            char between = cur == blw && cur && cur < OBSTACLE ? '|' : ' ';
            putc(' ', stdout); putc(between, stdout);
        }
        putc('\n', stdout);
    }
}

void fill_board_and_print(struct board *b, const char *layout) {
    int conflicts = fill_board(b, scratchbuf);
    print_board(b);
    if (conflicts) {
        switch (conflicts) {
            case -1: errx(1, "Your board wasn't big enough\n");
            case -2: errx(1, "The configuration contains an illegal character\n");
            case -3: errx(1, "The puzzle doesn't have any pieces!\n");
            default: errx(1, "You overfilled %d cells!\n", conflicts);
        }
    }
}

int pack(struct board *b, uint32_t dest[PACK_MAXSIZE]) {
    int *off = b->descr->off;
    int xcells[BOARD_SIZE] = {0};
    uint32_t acc = 0;
    int shift = 28;
    int bcount, i, j;
    for (j = 0, i = b->descr->ul, bcount = b->bcount; bcount; ++i) {
        int cell = b->cells[i];
        if (cell >= OBSTACLE || xcells[i]) continue;
        int t = b->piece[cell];
        if (t) {
            --bcount;
            acc += t << shift;
            for (int k = b->descr->offstart[t]; off[k]; ++k)
                xcells[i + off[k]] = 1;
        }
        if (!shift) {
            shift = 28;
            dest[j++] = acc;
            acc = 0;
        } else {
            shift -= 4;
        }
    }
    if (shift != 28) dest[j++] = acc;
    return j;
}

int unpack(struct board *b, uint32_t from[PACK_MAXSIZE]) {
    int *off = b->descr->off;
    bool *alt_empty = b->descr->alt_empty;
    int xcells[BOARD_SIZE] = {0};
    uint32_t acc = 0;
    int shift = 0;
    int bcount, i, j;
    for (j = 0, i = b->descr->ul, bcount = b->bcount; bcount; ++i) {
        if (b->cells[i] >= OBSTACLE || xcells[i]) continue;
        if (!shift) {
            acc = from[j++];
            shift = 28;
        } else {
            shift -= 4;
        }
        int t = (acc >> shift) & 0xf;
        if (t) {
            b->cells[i] = bcount;
            b->piece[bcount] = t;
            b->alt_piece[bcount] = alt_empty[t] ? 0 : t;
            b->place[bcount] = i;
            int offset;
            for (int k = b->descr->offstart[t]; (offset = off[k]); ++k) {
                xcells[i + offset] = 1;
                b->cells[i + offset] = bcount;
            }
            --bcount;
        } else {
            b->cells[i] = 0;
        }
    }
    for (; i <= b->descr->lr; ++i) 
        if (b->cells[i] < OBSTACLE && !xcells[i])
            b->cells[i] = 0;
    b->piece[0] = 0;
    b->alt_piece[0] = 0;
    return j;
}

void print_config(uint32_t config[], int n) {
    int j,t;
    for(j= 0;j<n-1;j++)printf("%08x",config[j]);
    for(t= config[n-1],j= 8;(t&0xf)==0;j--)t>>= 4;
    printf("%0*x",j,t);
}

//returns 1 if DFS should be continued else 0
bool hashin(struct board *b, struct solver *s, bool trick) {
    static uint32_t config[PACK_MAXSIZE];
    int n = pack(b, config);
    uint32_t h = hashcode(config[0]);
    for (int i = 1; i < n; ++i) h ^= hashcode(config[i]);
    h &= HASH_SIZE - 1;
    if (s->hash[h] && s->hash[h] >= s->cutoff) {
        int64_t bound = s->hash[h] - s->cutoff;
        for (uint32_t p = s->hash[h] & (MEM_SIZE - 1);
                bound >= 0 && s->pos[p];
                p = (p - s->pos[p]) & (MEM_SIZE - 1))
        {
            for (int i = 0; i < n; ++i) if (config[i] != s->pos[p + 2 + i]) goto nope;
            if (trick) {
                //only consider searching further if distance is d
                if (bound < s->shortcut) return false;
                uint32_t source = (p - s->source) & (MEM_SIZE - 1);
                if (s->pos[p + 1] == source) return false;
                s->pos[p + 1] = source;
                return true;
            }
            return false;
nope:
            bound -= s->pos[p];
        }
    }
    uint32_t p = s->curpos & (MEM_SIZE - 1);
    s->pos[p] = s->curpos - s->hash[h]; //Knuth propably made sure that this is < memsize
    s->pos[p + 1] = s->curpos - s->source;
    for (int i = 0; i < n; ++i) s->pos[p + 2 + i] = config[i];
    s->hash[h] = s->curpos;
    s->curpos += n + 2;

    //TODO: debug remove this
    if (s->curpos >= MEM_SIZE) err(1, "curpos > memsize");

    ++s->newconfigs;
    if (verbose) {
        print_config(config, n);
        putc('\n', stdout);
    }
    if (s->curpos > s->maxpos) {
        errx(1, "Not enough memory to solve this puzzle.\n");
    }
    if (n == s->goallen) {
        if (!alt_mode && h == s->goalhash) {
        } else if (alt_mode) {
        }
    }
    if (!alt_mode) {
        if (h == s->goalhash && n == s->goallen) {
            bool equal = true;
            for (int i = 0; i < n && equal; equal = config[i] == s->goal[i], ++i);
            if (equal) longjmp(success_point, 1);
        }
    } else {
        bool equal = true;
        int sel, i = 0;
        while (equal && (sel = s->alt_goalsel[i++])) {
            int k = b->cells[sel];
            equal &= s->alt_goalcells[sel] == b->alt_piece[k];
        }
        if (equal) longjmp(success_point, 1);
    }
    //TODO: this is only for debugging
    //if (hmgetp_null(debug, *(uint64_t *)config)) {
    //    printf("\n\nERROR: inserted config twice!\n");
    //    print_config(config, n);
    //    putc('\n', stdout);
    //    exit(EXIT_FAILURE);
    //}
    //hmputs(debug, (struct dmap){*(uint64_t *)config});
    return trick;
}

void move(struct board *b, struct solver *s, int k, int del, int delo) {
    int i = b->place[k];
    int t = b->piece[k];
    int start = b->descr->offstart[t];
    int *cells = b->cells;
    const int *off = b->descr->off;
    //remove piece
    for (int j = start; ;++j) {
        cells[i + off[j]] = 0;
        if (!off[j]) break;
    }
    bool illegal = false;
    //check if move possible
    for (int j = start; ;++j) {
        if (cells[i + off[j] + del]) {
            illegal = true;
            goto illegal;
        }
        if (!off[j]) break;
    }
    //shift piece
    for (int j = start; ;++j) {
        cells[i + off[j] + del] = k;
        if (!off[j]) break;
    }
    bool continue_dfs = hashin(b, s, style == 2);
    //unmove piece
    for (int j = start; ;++j) {
        cells[i + off[j] + del] = 0;
        if (!off[j]) break;
    }
illegal:
    for (int j = start; ;++j) {
        cells[i + off[j]] = k;
        if (!off[j]) break;
    }
    if (illegal || (!continue_dfs && style != 1)) return;
    if (style == 1) move(b, s, k, del + delo, delo);
    else {
        for (int d = 0; d < 4; ++d) {
            int new_del = s->delta[d];
            if (new_del == -delo) continue;
            move(b, s, k, del + new_del, new_del);
        }
    }
}

void supermove(
        struct board *b,
        struct solver *s,
        int super[],
        int acells[],
        int del,
        int delo
) {
    int *cells = b->cells;
    bool illegal = false;
    for (int j = 0; super[j]; ++j) {
        cells[super[j]] = 0;
    }
    for (int j = 0; super[j]; ++j) {
        if (cells[super[j] + del]) {
            illegal = true;
            goto illegal;
        }
    }
    for (int j = 0; super[j]; ++j) {
        cells[super[j] + del] = acells[super[j]];
    }
    bool continue_dfs = hashin(b, s, style == 5);
    for (int j = 0; super[j]; ++j) {
        cells[super[j] + del] = 0;
    }
illegal:
    for (int j = 0; super[j]; ++j) {
        cells[super[j]] = acells[super[j]];
    }
    if (illegal || (!continue_dfs && style != 4)) return;
    if (style == 4) supermove(b, s, super, acells, del + delo, delo);
    else {
        for (int d = 0; d < 4; ++d) {
            int new_del = s->delta[d];
            if (new_del == -delo) continue;
            supermove(b, s, super, acells, del + new_del, new_del);
        }
    }
}

void ideals(struct supermove_board *b, struct board *ab, struct solver *s, int del) {
    static int perm[BOARD_MAXCELLS + 1];
    static int iperm[BOARD_MAXCELLS + 1];
    static bool decision[BOARD_MAXCELLS];
    static int inx[BOARD_MAXCELLS];
    static int lstart[BOARD_MAXCELLS];
    static int super[BOARD_MAXCELLS];

    int ul = b->base.descr->ul;
    int bcount = b->base.bcount;
    int *cells = b->base.cells;
    for (int v = 0; v <= bcount; ++v) b->out[v] = b->in[v] = -1;
    for (int v = 0; v <= bcount; ++v) {
        for (int i = b->head[v]; i >= ul; i = b->link[i]) {
            int dest = i - del;
            int u = cells[dest];
            if (u != v && u >= 0 && (b->out[u] < 0 || cells[b->out[u]] != v)) {
                b->olink[i] = b->out[u];
                b->out[u] = i;
                b->ilink[dest] = b->in[v];
                b->in[v] = dest;
            }
        }
    }

    for (int i = 0; i <= bcount; ++i) perm[i] = iperm[i] = i;
    int lvl = 0; //represents the numbering of each superpiece => 0 is stuck piece
    int eol = 0; //end-of-list in super
    int l;
    int top; //top of BFS queue (vacant)
excl:
    decision[lvl] = 0;
    lstart[lvl] = eol; //we remember the eol of last include
    for (l = inx[lvl], top = l + 1; l < top; ++l) {
        int v = perm[l];
        for (int i = b->in[v]; i >= 0; i = b->ilink[i]) {
            int u = cells[i];
            int l = iperm[u];
            //TODO: just increment top if == (exchg is nop then)
            //exchanges perm[top] with u (in perm)
            if (l >= top) {
                int w = perm[top];
                perm[top] = u;
                perm[l] = w;
                iperm[u] = top;
                iperm[w] = l;
                ++top;
            }
        }
        if (decision[0] == 1)
            for (int i = b->head[v]; i >= 0; i = b->link[i])
                super[eol++] = i;
    }
    if (top > bcount) {
        if (eol) {
            super[eol] = 0;
            if (decision[0] == 0) supermove(ab, s, super, cells, del, del);
            else supermove(ab, s, super, cells, -del, -del);
        }
        goto incl;
    }
    inx[++lvl] = top;
    goto excl;
incl:
    decision[lvl] = 1;
    eol = lstart[lvl];
    for (l = inx[lvl], top = l + 1; l < top; ++l) {
        int u = perm[l];
        for (int i = b->out[u]; i >= 0; i = b->olink[i]) {
            int v = cells[i];
            int k = iperm[v];
            if (k >= top) {
                int w = perm[top];
                perm[top] = v;
                perm[k] = w;
                iperm[v] = top;
                iperm[w] = k;
                ++top;
            }
        }
        if (decision[0] == 0)
            for (int i = b->head[u]; i >= 0; i = b->link[i])
                super[eol++] = i;
    }
    if (top > bcount) {
        if (eol) {
            super[eol] = 0;
            if (decision[0] == 0) supermove(ab, s, super, cells, del, del);
            else supermove(ab, s, super, cells, -del, -del);
        }
        goto backup;
    }
    inx[++lvl] = top;
    goto excl;
backup:
    while (lvl && decision[--lvl]);
    if (lvl || !decision[0]) goto incl;
}

void solve(struct solver *s, struct board *b, struct supermove_board *ab) {
    struct board_descr *descr = b->descr;
    memset(s->hash, 0, sizeof(s->hash));
    s->pos[0] = 0;
    s->maxpos = -1;
    //theoretically milestone doesn't need to be an array but could just be 3 ints
    s->curpos = s->milestone[0] = s->cutoff = 1;
    s->source = s->newconfigs = 0;
    if (verbose) puts("*** Distance 0:");
    hashin(b, s, false);
    int *delta = s->delta;
    delta[0] = 1;
    delta[1] = -1;
    delta[2] = descr->width;
    delta[3] = -descr->width;
    for (int d = 1; d < MAXMOVES; ++d) {
        s->distance = d;
        if (verbose) printf("*** Distance %d:\n", d);
        s->milestone[d] = s->curpos;
        s->newconfigs = 0;
        if (d > 1) s->cutoff = s->milestone[d - 2];
        s->shortcut = s->curpos - s->cutoff;
        s->maxpos = s->cutoff + MEM_SIZE;
        unsigned j;
        for (s->source = s->milestone[d - 1];
                s->source < s->milestone[d];
                s->source += j)
        {
            uint32_t *srcconf = &s->pos[(s->source & (MEM_SIZE - 1)) + 2];
            j = unpack(b, srcconf) + 2;
            if (verbose) {
                printf("* Exploring ");
                print_config(srcconf, j - 2);
                putc('\n', stdout);
            }
            if (style < 3) {
                for (int i = 0; i < 4; ++i) 
                    for (int k = 1; k <= b->bcount; ++k)
                        move(b, s, k, delta[i], delta[i]);
                continue;
            }
            for (int i = 0; i <= b->bcount; ++i) ab->head[i] = -1;
            for (int i = 0; i <= descr->lr + descr->width; ++i) {
                int k = b->cells[i];
                if (k) {
                    if (k >= OBSTACLE) k = 0;
                    ab->link[i] = ab->head[k];
                    ab->head[k] = i;
                } else k = -1;
                ab->base.cells[i] = k;
            }
            ideals(ab, b, s, descr->width);
            //not strictly necessary (skips a few useless checks)
            ab->head[0] = descr->lr + 1;
            ideals(ab, b, s, 1);
        }
        if (!s->newconfigs) {
            puts("The puzzle is unsolvable (the solver got stuck)!");
            exit(EXIT_SUCCESS);
        }
    }
    printf("Couldn't find a solution with <= %d moves.\n", MAXMOVES);
    exit(EXIT_SUCCESS);
}

void test_pack_unpack(struct board *board, struct board *aboard) {
    uint32_t config[PACK_MAXSIZE];
    uint32_t aconfig[PACK_MAXSIZE];
    int ret = pack(board, config);
    printf("%i\n", ret);
    assert(ret == 2);
    assert(config[0] == 0x12000000);
    assert(config[1] == 0x00033000);
    ret = pack(aboard, aconfig);
    assert(ret == 2);
    assert(aconfig[0] == 0x00000033);
    assert(aconfig[1] == 0x00100200);
    ret = unpack(board, aconfig);
    assert(ret == 2);
    puts("\nstart board");
    print_board(board);
    ret = unpack(aboard, config);
    assert(ret == 2);
    puts("\nend board");
    print_board(aboard);
}

void print_usage_exit(void) {
    errx(1, "Usage: [--verbose] [--help] [--style 0..5]");
}

void get_cmdline_opts(int argc, char *argv[]) {
    struct option options[] = {
        {.name = "verbose", .val = 'v'},
        {.name = "help", .val = 'h'},
        {.name = "style", .val = 's', .has_arg = required_argument},
        {.name = "alternative", .val = 'a'},
        {0},
    };
    int opt;
    while ((opt = getopt_long(argc, argv, "vahs:", options, NULL)) != -1) {
        switch (opt) {
            case 'v':
                verbose = true;
                break;
            case 'a':
                alt_mode = true;
                break;
            case 'h': 
                //TODO:
                puts("This should be a help message");
                exit(EXIT_SUCCESS);
                break;
            case 's':
                style = atoi(optarg);
                if (style < 0 || style > 5) {
                    errx(1, "Invalid style!\n");
                }
                break;
            default:
                print_usage_exit();
        }
    }
    if (optind < argc) print_usage_exit();
}

int main(int argc, char *argv[]) {
    get_cmdline_opts(argc, argv);
    fgets(scratchbuf, sizeof(scratchbuf), stdin);
    static struct board_descr descr;
    if (sscanf(scratchbuf, "%d x %d", &descr.rows, &descr.cols) != 2
            || descr.rows <= 0 || descr.cols <= 0)
    {
        errx(1, "Bad specification of rows x cols!\n");
    }
    if (descr.rows * descr.cols > BOARD_MAXCELLS) boardover();
    descr.width = descr.cols + 1;
    descr.ul = descr.width;
    descr.lr = (descr.rows + 1) * descr.width - 2;

    int curo = 0;
    for (int i = 0; i < MAX_PIECES; ++i) descr.offstart[i] = -1;
    while (true) {
        int t;
        if (!fgets(scratchbuf, sizeof(scratchbuf), stdin)) break;
        if (scratchbuf[0] == '\n') continue;
        if (scratchbuf[1] != ' ' || scratchbuf[2] != '=' || scratchbuf[3] != ' ') break;
        if (scratchbuf[0] >= '1' && scratchbuf[0] <= '9') {
            t = scratchbuf[0] - '0';
        } else if (scratchbuf[0] >= 'a' && scratchbuf[0] <= 'f') {
            t = scratchbuf[0] - 'a' + 10;
        } else {
            errx(1, "Bad piece name (%c)!\n", scratchbuf[0]);
        }
        if (descr.offstart[t] >= 0) {
            warnx("WARN: Redefinition of piece %c is being ignored.\n", scratchbuf[0]);
            continue;
        }
        descr.offstart[t] = curo;
        {
            char *p = scratchbuf + 4;
            int col, offset;
            col = offset = 0;
            int origin = -1;
            while (true) {
                switch (*p) {
                    case '1':
                        if (origin < 0) origin = offset;
                        else descr.off[curo++] = offset - origin;
                        if (curo >= BOARD_MAXCELLS) boardover();
                    case '0':
                        ++col; ++offset;
                        break;
                    case '/':
                        offset += descr.width - col;
                        col = 0;
                        break;
                    case 'x':
                        descr.alt_empty[t] = true;
                        break;
                    case '\n': 
                        goto offsets_done;
                    default:
                        errx(1, "Bad character '%c' in definition of piece %c!\n", *p, t);
                }
                ++p;
            }
offsets_done:
            if (origin < 0) {
                errx(1, "Piece %c is empty!\n", scratchbuf[0]);
            }
            descr.off[curo++] = 0;
            if (curo >= BOARD_MAXCELLS) boardover();
        }
    }

    struct board *board = malloc(sizeof(struct board));
    struct supermove_board *smboard = malloc(sizeof(struct supermove_board));
    struct board *aboard = (struct board *)smboard;
    struct solver *solver = malloc(sizeof(struct solver));
    if (!(board || smboard || solver)) {
        errx(1, "Not enough memory to allocated necessary data structures!\n");
    }
    aboard->descr = board->descr = &descr;
    puts("Starting configuration:");
    if (!alt_mode) fill_board_and_print(aboard, scratchbuf);
    else fill_board_and_print(board, scratchbuf);

    fgets(scratchbuf, sizeof(scratchbuf), stdin);
    puts("\nStopping configuration:");
    if (!alt_mode) fill_board_and_print(board, scratchbuf);
    else fill_board_and_print(aboard, scratchbuf);

    putc('\n', stdout);

    int balance[MAX_PIECES] = {0};
    for (int i = descr.ul; i <= descr.lr; ++i) {
        if ((aboard->cells[i] == OBSTACLE) != (board->cells[i] == OBSTACLE))
            errx(1, "The dead cells (x's) are in different places!\n");
        if (aboard->cells[i] < OBSTACLE) {
            ++balance[aboard->piece[aboard->cells[i]]];
            --balance[board->piece[board->cells[i]]];
        }
    }
    for (int i = 0; i < MAX_PIECES; ++i) 
        if (balance[i] && 
                (!alt_mode || (i != 0 && balance[i] > 0 && !descr.alt_empty[i]))) 
            errx(1, "Wrong number of pieces in the stopping configuration!\n");
    
    int n = pack(aboard, solver->goal);
    aboard->bcount = board->bcount; //for alt_mode
    solver->goallen = n;
    pack(board, solver->start);
    static unsigned d = 0;
    static int step = 1;
restart:
    if (!alt_mode) {
        solver->goalhash = 0;
        for (int i = 0; i < n; ++i) {
            solver->goalhash ^= hashcode(solver->goal[i]);
        }
        solver->goalhash &= HASH_SIZE - 1;
    } else {
        step = -1;
        int s = 0;
        for (int i = descr.ul; i <= descr.lr; ++i) {
            int k = aboard->cells[i];
            if (!k || k >= OBSTACLE) continue;
            int t = aboard->alt_piece[k];
            solver->alt_goalsel[s++] = i;
            solver->alt_goalcells[i] = t;
        }
        solver->alt_goalsel[s] = 0;
    }

    if (setjmp(success_point)) {
        if (alt_mode) {
            d = solver->distance;
        }
        printf("SUCCESS!\n\n*** Distance %u:\n", d);
        print_board(board);
        d += step;
        uint64_t source = solver->source;
        uint32_t back;
        int64_t bound;
        for (bound = MEM_SIZE - (solver->curpos - source - 1);
                bound > 0 && source;
                bound -= back, d += step)
        {
            uint32_t p = source & (MEM_SIZE - 1);
            unpack(board, &solver->pos[p + 2]);
            printf("\n*** Distance %d:\n", d);
            print_board(board);
            back = solver->pos[p + 1];
            source -= back;
        }
        if (bound > 0 || !source) {
            exit(EXIT_SUCCESS);
        }
        printf("\nUnfortunately I've forgotten how to get to distance %d,\n\
so I'll have to reconstruct that part.\n", d);
        d -= step;
        alt_mode = false;
        solver->goallen = pack(board, solver->goal);
        unpack(board, solver->start);
        hmfree(debug);
        debug = NULL;
        goto restart;
}

    solve(solver, board, smboard);
}
