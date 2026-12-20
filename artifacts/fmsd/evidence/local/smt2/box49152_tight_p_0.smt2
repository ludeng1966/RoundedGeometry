; SAT iff a closed-box counterexample exists. Finite rank image, RNE.
(set-logic QF_FP)
(declare-fun x0 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #xc7400000) x0) (fp.leq x0 ((_ to_fp 8 24) #xc7400000))))
(declare-fun x1 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #x47400080) x1) (fp.leq x1 ((_ to_fp 8 24) #x47400080))))
(define-fun y1 () (_ FloatingPoint 8 24) (fp.add RNE x0 x1))
(declare-fun x2 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #x47400180) x2) (fp.leq x2 ((_ to_fp 8 24) #x47400180))))
(define-fun y2 () (_ FloatingPoint 8 24) (fp.add RNE x0 x2))
(assert (not 
 (and (fp.leq ((_ to_fp 8 24) #x3f003cb9) y1) (fp.leq y1 ((_ to_fp 8 24) #x3f004347)) (fp.leq ((_ to_fp 8 24) #x3fc01e5d) y2) (fp.leq y2 ((_ to_fp 8 24) #x3fc021a3)))
))
(check-sat)
