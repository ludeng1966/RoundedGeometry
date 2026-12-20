; SAT iff a closed-box counterexample exists. Finite rank image, RNE.
(set-logic QF_FP)
(declare-fun x0 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #xcb000002) x0) (fp.leq x0 ((_ to_fp 8 24) #xcb000002))))
(declare-fun x1 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #x4b000004) x1) (fp.leq x1 ((_ to_fp 8 24) #x4b000005))))
(define-fun y1 () (_ FloatingPoint 8 24) (fp.add RNE x0 x1))
(assert (not (or
 (and (fp.leq ((_ to_fp 8 24) #x3f800000) y1) (fp.leq y1 ((_ to_fp 8 24) #x40000000)))
 (and (fp.leq ((_ to_fp 8 24) #x40400000) y1) (fp.leq y1 ((_ to_fp 8 24) #x40800000)))
)))
(check-sat)
