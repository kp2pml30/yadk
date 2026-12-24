# shellcheck shell=bash
# Sourced by the gates: their tests end runs by INT and PIPE, but what a script starts with `&` ignores INT and a systemd
# unit without IgnoreSIGPIPE=no ignores PIPE, and a shell cannot undo that
ignored=$((16#$(awk '/^SigIgn:/ { print $2 }' "/proc/$$/status")))
for signal in INT PIPE; do
	((!(ignored >> ($(kill -l $signal) - 1) & 1))) || { echo "$0: started with SIG$signal ignored, which its tests need" >&2; exit 1; }
done
unset ignored signal
