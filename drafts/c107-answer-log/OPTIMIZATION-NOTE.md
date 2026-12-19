## The ceiling-log index bound does not require a longer verifier timeout

A positive integer (n) needs (b=lfloorlog_2 nfloor+1)
binary digits. Upper-bounding its length by (lceillog_2 nceil)
misses powers of two. But (ble lceillog_2 nceil+1), so the
manuscript's requirement (2lceillog_2 nceille T) gives
(2ble T+2). The tree encoding of the binary index uses at most
(4b+1le 2T+5) symbols.

For (Tge2), this fits the existing (4T+1) fixed-input bound and
the existing (3(T+sigma+1)) index contribution to the interpreter
runtime bound. When (Tle1), the index has at most one binary digit
and its encoding needs at most five symbols. At (T=1) this fits
(4T+1), and at (T=0) the tableau's fixed baseline exceeds five
symbols. Since every decider description has positive encoded size,
those five symbols also fit (3(T+sigma+1)) at small (T).

The compiler, its tableau, the original decider input, the accepting
predicate with timeout (T), and the two answer alphabets with length
limit (T) can therefore all stay unchanged. The added slack is only
in an estimate for the size of the index representation.
