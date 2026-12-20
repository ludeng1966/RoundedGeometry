; SAT iff a closed-box counterexample exists. Finite rank image, RNE.
(set-logic QF_FP)
(declare-fun x0 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #xc4c00002) x0) (fp.leq x0 ((_ to_fp 8 24) #xc4c00001))))
(declare-fun x1 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #x44c01001) x1) (fp.leq x1 ((_ to_fp 8 24) #x44c01002))))
(define-fun y1 () (_ FloatingPoint 8 24) (fp.add RNE x0 x1))
(declare-fun x2 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #x44c03001) x2) (fp.leq x2 ((_ to_fp 8 24) #x44c03002))))
(define-fun y2 () (_ FloatingPoint 8 24) (fp.add RNE x0 x2))
(assert (not 
 (and (fp.leq ((_ to_fp 8 24) #x3efff972) y1) (fp.leq y1 ((_ to_fp 8 24) #x3f000347)) (fp.leq ((_ to_fp 8 24) #x3fbffe5d) y2) (fp.leq y2 ((_ to_fp 8 24) #x3fc001a3)))
))
(check-sat)
