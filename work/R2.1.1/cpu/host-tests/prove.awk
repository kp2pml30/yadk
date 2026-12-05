BEGIN {
  p["x_movValue"]="anrl"; p["x_movFrame"]="anrr"
  p["x_writeArgs"]="(iand (Lsyl anl anllr) (Lsyl (anwr anlr) anllr))"
  p["x_writeBytes"]="(Lsyl anrr anllr)"; p["x_writeProjection"]="anlr"
  p["x_writeRegs"]="anrl"; p["x_writeFrame"]="anrr"; p["x_exitBit"]="anr"
  p["x_movPreserves"]="(iani (iani (anll h1) h2) (ax_gen (hPoint (hWordAt (bi2i (hWordCong (x_movValue h4)) h3)) (eal (x_movFrame h4)) (eal (anri h1)))))"
  p["x_writePreserves"]="(iani (iani (anll h1) h2) (ax_gen (hPoint (iand (iand (hWordAt (bi2i (hWordCong (anll (x_writeRegs h3))) (hResult h3))) (hWordAt (anlr (x_writeRegs h3)))) (iand (hWordAt (anrl (x_writeRegs h3))) (hWordAt (anrr (x_writeRegs h3))))) (eal (x_writeFrame h3)) (eal (anri h1)))))"
  p["x_faultNotExit"]="(con3 (Lsyl orl anll))"
  p["x_writeFull"]="(iani (iani h1 (iani h3 (orl (iani (iani h4 (orl mEqId)) mEqId)))) h2)"
  p["x_writeShort"]="(iani (iani h1 (iani h3 (orl (iani (iani (anli h4) (orr (anri h4))) mEqId)))) h2)"
  p["x_writeError"]="(iani (iani h1 (iani h3 (orr (iani h4 mEqId)))) h2)"
}
/^import / { sub(/\.mm0/,".mm1") }
/^theorem x_movPreserves/ {while ((getline hline < helpers)>0) print hline}
/^theorem / {
  name=$2; if (!(name in p)) exit 2; sub(/^theorem /,"pub theorem ")
  n=0; while (match($0, /: \$ [^$]* \$ >/)) {
    h=substr($0,RSTART+2,RLENGTH-4); sub(/: \$ [^$]* \$ >/," (h" (++n) ": " h "): "); gsub(/:  +/,": ")
  }
  sub(/;$/," = (fresh '" p[name] ");")
}
{print}
