; SAT iff a closed-box counterexample exists. Finite rank image, RNE.
(set-logic QF_FP)
(declare-fun x0 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #xc4c00000) x0) (fp.leq x0 ((_ to_fp 8 24) #xc4c00000))))
(declare-fun x1 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #x44c01000) x1) (fp.leq x1 ((_ to_fp 8 24) #x44c01000))))
(define-fun y1 () (_ FloatingPoint 8 24) (fp.add RNE x0 x1))
(declare-fun x2 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #x44c03000) x2) (fp.leq x2 ((_ to_fp 8 24) #x44c03000))))
(define-fun y2 () (_ FloatingPoint 8 24) (fp.add RNE x0 x2))
(assert (not 
 (and (fp.leq ((_ to_fp 8 24) #x3efd70a4) y1) (fp.leq y1 ((_ to_fp 8 24) #x3f0147ae)) (fp.leq ((_ to_fp 8 24) #x3fbf5c29) y2) (fp.leq y2 ((_ to_fp 8 24) #x3fc0a3d7)))
))
(check-sat)
