#include <stdio.h>
#include <err.h>
#include <stdbool.h>
#include <assert.h>

#define BOARD_MAXCELLS 256
#define BOARD_SIZE (BOARD_MAXCELLS * 3 + 2)
#define MAX_PIECES 16

#define BOUNDARY 999999
#define OBSTACLE 999998

#define cell(j, k) (board->cells[board->descr->ul + (j) * board->descr->width + (k)])

char scratchbuf[1024];

struct board_descr {
    int rows;
    int cols;
    int width;
    int ul;
    int lr;
    int off[BOARD_MAXCELLS]; //piece block descriptions by offsets
    int offstart[MAX_PIECES]; //start of piece in offset array
};

struct board {
    struct board_descr *descr;
    int cells[BOARD_SIZE];
    int piece[BOARD_MAXCELLS]; //piece names TODO: why does Knuth have two of those?
    int place[BOARD_MAXCELLS]; //top-left position of block
};

static inline void boardover(void) {
    errx(1, "Board too big. Maximum size is %d.\n", BOARD_MAXCELLS);
}

int fill_board(struct board *board, const char *layout) {
    const struct board_descr *descr = board->descr;
    for (int i = 0; i < descr->ul; ++i)
        board->cells[i] = BOUNDARY;
    for (int i = descr->ul; i <= descr->lr; ++i)
        board->cells[i] = -1;
    for (int i = descr->ul + descr->cols; i <= descr->lr; i += descr->width)
        board->cells[i] = BOUNDARY;
    for (int i = descr->lr + 1; i <= descr->lr + descr->width; ++i)
        board->cells[i] = BOUNDARY;
    board->piece[0] = 0;
    char c;
    int conflicts, bcount;
    conflicts = bcount = 0;
    int i = descr->ul;
    while ((c = *layout++) != '\n') {
        while (board->cells[i] >= 0) if (++i > descr->lr) return -1;
        int t = 0;
        if (c == '0') board->cells[i] = 0;
        else if (c >= '1' && c <= '9') t = c - '0';
        else if (c >= 'a' && c <= 'f') t = c - 'a' + 10;
        else if (c == 'x') board->cells[i] = OBSTACLE;
        else return -2;
        if (t) {
            ++bcount;
            board->piece[bcount] = t;
            board->place[bcount] = i;
            board->cells[i] = bcount;
            for (int k = descr->offstart[t]; descr->off[k]; ++k) {
                int target = i + descr->off[k];
                if (target < descr->ul 
                        || target > descr->lr 
                        || board->cells[target] >= 0) ++conflicts;
                else board->cells[target] = bcount;
            }
        }
        ++i;
    }
    for (; i <= descr->lr; ++i) if (board->cells[i] < 0) board->cells[i] = 0;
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

int main(int argc, char *argv[]) {
    fgets(scratchbuf, sizeof(scratchbuf), stdin);
    struct board_descr descr;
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
                        //TODO: we are not validating col?
                        break;
                    case '/':
                        offset += descr.width - col;
                        col = 0;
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
    struct board board, aboard;
    board.descr = aboard.descr = &descr;
    int ret = fill_board(&board, scratchbuf);
    printf("fill_board(): %i\n\n", ret);
    print_board(&board);
    //TODO: debug this shit
}
