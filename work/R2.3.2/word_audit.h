#include <string.h>

static const char *const audit_targets[] = {
  "wKey", "wR", "wW", "wNum", "wAdd", "wSub", "wLt", "wZext", "wByte", "wOp"
};
static const struct { const char *thm, *target; } audit_interface[] = {
  {"wRCong", "wR"}, {"wWCong", "wW"}, {"wNumCong", "wNum"},
  {"wSubCong1", "wSub"}, {"wSubCong2", "wSub"}, {"wSubCong3", "wSub"},
  {"wLtCong1", "wLt"}, {"wLtCong2", "wLt"}, {"wByteCong2", "wByte"}, {"wByteCong3", "wByte"},
  {"wAddCong2", "wAdd"}, {"wAddCong3", "wAdd"}
};
#define COUNT(a) (sizeof(a) / sizeof((a)[0]))
static u32 audit_ids[COUNT(audit_targets)], audit_total, audit_allowed;

static void audit_init(header *h) {
  for (size_t j = 0; j < COUNT(audit_targets); ++j) {
    unsigned found = 0;
    for (u32 i = 0; i < h->num_terms; ++i) {
      const char *name = lookup_term(i);
      if (name && !strcmp(name, audit_targets[j])) { audit_ids[j] = i; ++found; }
    }
    if (found != 1) {
      fprintf(stderr, "word audit: expected one indexed term named %s, found %u\n", audit_targets[j], found);
      exit(2);
    }
  }
}

static void audit_unfold(u32 id) {
  ++audit_total;
  for (size_t j = 0; j < COUNT(audit_targets); ++j) {
    if (id != audit_ids[j]) continue;
    const char *stmt = lookup_stmt(g_stmt);
    for (size_t k = 0; k < COUNT(audit_interface); ++k) {
      if (IS_CMD_STMT_THM(*g_stmt) && stmt && !strcmp(stmt, audit_interface[k].thm) &&
          !strcmp(audit_targets[j], audit_interface[k].target)) { ++audit_allowed; return; }
    }
    fprintf(stderr, "word audit: %s unfolds %s at MMB offset 0x%lX\n",
            stmt ? stmt : "<unnamed>", audit_targets[j], (unsigned long)(g_cmd - g_file));
    exit(1);
  }
}
