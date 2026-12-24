#!/usr/bin/env bash
# The compilers from lists of passes (bootstrap/sx/pipeline): their sources are the written ones, and a list that does not fit
# stops with the name of what is missing
# Usage: pipeline.sh YA-ELAB
set -euo pipefail
lisp=$(realpath "$1")
cd "$(dirname "$0")/../.."

"$lisp" -I . bootstrap/sx/pipeline/sources.scm
# stops CASE PART..: the case of pipeline.scm fails, and its message has each PART
stops() {
	local out case=$1
	shift
	! out=$("$lisp" -I . -I elab elab/tests/pipeline.scm "$case" 2>&1) || { echo "pipeline: $case: taken" >&2; exit 1; }
	for part; do
		[[ $out == *"$part"* ]] || { echo "pipeline: $case: no \"$part\" in: $out" >&2; exit 1; }
	done
}
stops languages 'no joint' ol-program yb_traces yo_traces
stops parameters 'no joint' ol-program 'yb_lowTraces c1' 'yb_lowTraces c2'
stops types 'nothing gives' 'sx_isList sxt_OBlock I'
stops errors 'not 1 error for each step' a-main
stops need 'no fact' small ol-program
echo "pipeline: 5 lists refused"
