; SAT iff a closed-box counterexample exists. Finite rank image, RNE.
(set-logic QF_FP)
(declare-fun x0 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #xcc260ccc) x0) (fp.leq x0 ((_ to_fp 8 24) #xcc260cca))))
(declare-fun x1 () (_ FloatingPoint 8 24))
(assert (and (fp.leq ((_ to_fp 8 24) #x4c260cea) x1) (fp.leq x1 ((_ to_fp 8 24) #x4c260cec))))
(define-fun y1 () (_ FloatingPoint 8 24) (fp.add RNE x0 x1))
(assert (not 
 (and (fp.leq ((_ to_fp 8 24) #x42f80000) y1) (fp.leq y1 ((_ to_fp 8 24) #x43040000)))
))
(check-sat)
