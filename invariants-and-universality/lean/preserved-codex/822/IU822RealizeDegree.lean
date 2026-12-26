import IU822RealizeBase
import IU822Degree

namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle

theorem dpartialGraph (f : α) :
    Expressible (M := M) (fun v => partialGraph (v f)) :=
  dand (dall (dimp (dmem (.inr ()) (.inl f)) (dex (dex (dand (dnat (.inl (.inr ()))) (dand (dnat (.inr ())) (dorderedPair (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())))))))) (dall (dall (dall (dimp (dapp (.inl (.inl (.inl f))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dimp (dapp (.inl (.inl (.inl f))) (.inl (.inl (.inr ()))) (.inr ())) (deq (.inl (.inr ())) (.inr ())))))))

theorem dpairCode (a b p : α) :
    Expressible (M := M) (fun v => pairCode (v a) (v b) (v p)) :=
  dand (dnat a) (dand (dnat b) (dand (dnat p) (dor (dand (dmem a b) (dex (dand (dmul (.inl b) (.inl b) (.inr ())) (dadd (.inr ()) (.inl a) (.inl p))))) (dand (dnot (dmem a b)) (dex (dex (dand (dmul (.inl (.inl a)) (.inl (.inl a)) (.inl (.inr ()))) (dand (dadd (.inl (.inr ())) (.inl (.inl a)) (.inr ())) (dadd (.inr ()) (.inl (.inl b)) (.inl (.inl p)))))))))))

theorem dprecRun (f h p y : α) :
    Expressible (M := M) (fun v => precRun (v f) (v h) (v p) (v y)) :=
  dex (dex (dex (dex (dex (dex (dex (dand (dpairCode (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl p)))))))) (dand (dzero (.inl (.inl (.inl (.inl (.inr ())))))) (dand (domega (.inl (.inl (.inl (.inr ()))))) (dand (dsucc (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inr ())))) (dand (dgraph (.inl (.inr ())) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inr ()))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl f))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inr ())) (dand (dapp (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inr ()))))) (.inr ())) (dand (dapp (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl y)))))))) (dall (dimp (dmem (.inr ()) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (dex (dex (dex (dex (dex (dand (dsucc (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inr ()))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ())))) (dand (dpairCode (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dand (dpairCode (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))))))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl h))))))))))))) (.inr ()) (.inl (.inl (.inr ()))))))))))))))))))))))))))))))

theorem dsearchRun (f a n : α) :
    Expressible (M := M) (fun v => searchRun (v f) (v a) (v n)) :=
  dex (dex (dex (dex (dand (dsucc (.inl (.inl (.inl (.inl n)))) (.inl (.inl (.inl (.inr ()))))) (dand (domega (.inl (.inl (.inr ())))) (dand (dgraph (.inl (.inr ())) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dzero (.inr ())) (dand (dapp (.inl (.inr ())) (.inl (.inl (.inl (.inl n)))) (.inr ())) (dand (dall (dimp (dmem (.inr ()) (.inl (.inl (.inl (.inl (.inr ())))))) (dex (dex (dand (dpairCode (.inl (.inl (.inl (.inl (.inl (.inl (.inl a))))))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl f))))))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ()))) (.inr ())))))))) (dall (dimp (dmem (.inr ()) (.inl (.inl (.inl (.inl (.inl n)))))) (dnot (dapp (.inl (.inl (.inr ()))) (.inr ()) (.inl (.inr ())))))))))))))))

theorem dbasic (g : α) :
    Expressible (M := M) (fun v => basic (v g)) :=
  dor (dand (dpartialGraph g) (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dnat (.inr ())) (diff (dapp (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (dzero (.inr ())))))))) (dor (dand (dpartialGraph g) (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dnat (.inr ())) (diff (dapp (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (dsucc (.inl (.inr ())) (.inr ())))))))) (dor (dand (dpartialGraph g) (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dnat (.inr ())) (diff (dapp (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (dex (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inr ()))))))))))) (dand (dpartialGraph g) (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dnat (.inr ())) (diff (dapp (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (dex (dpairCode (.inr ()) (.inl (.inr ())) (.inl (.inl (.inr ())))))))))))))

theorem dcombine (f h g : α) :
    Expressible (M := M) (fun v => combine (v f) (v h) (v g)) :=
  dor (dand (dpartialGraph g) (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dnat (.inr ())) (diff (dapp (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (dex (dex (dand (dapp (.inl (.inl (.inl (.inl f)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl (.inl h)))) (.inl (.inl (.inl (.inr ())))) (.inr ())) (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inr ())))))))))))))) (dor (dand (dpartialGraph g) (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dnat (.inr ())) (diff (dapp (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (dex (dand (dapp (.inl (.inl (.inl h))) (.inl (.inl (.inr ()))) (.inr ())) (dapp (.inl (.inl (.inl f))) (.inr ()) (.inl (.inr ()))))))))))) (dand (dpartialGraph g) (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dnat (.inr ())) (diff (dapp (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (dprecRun (.inl (.inl f)) (.inl (.inl h)) (.inl (.inr ())) (.inr ())))))))))

theorem dclosed (C : α) :
    Expressible (M := M) (fun v => closed (v C)) :=
  dand (dall (dimp (dbasic (.inr ())) (dmem (.inr ()) (.inl C)))) (dand (dall (dall (dall (dimp (dmem (.inl (.inl (.inr ()))) (.inl (.inl (.inl C)))) (dimp (dpartialGraph (.inl (.inl (.inr ())))) (dimp (dmem (.inl (.inr ())) (.inl (.inl (.inl C)))) (dimp (dpartialGraph (.inl (.inr ()))) (dimp (dcombine (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dmem (.inr ()) (.inl (.inl (.inl C)))))))))))) (dall (dall (dimp (dmem (.inl (.inr ())) (.inl (.inl C))) (dimp (dpartialGraph (.inl (.inr ()))) (dimp (dand (dpartialGraph (.inr ())) (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dnat (.inr ())) (diff (dapp (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dsearchRun (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ())))))))) (dmem (.inr ()) (.inl (.inl C)))))))))

theorem drecursiveIn (f oracle : α) :
    Expressible (M := M) (fun v => recursiveIn (v f) (v oracle)) :=
  dall (dimp (dclosed (.inr ())) (dimp (dmem (.inl oracle) (.inr ())) (dmem (.inl f) (.inr ()))))

theorem dturingLe (x y : α) :
    Expressible (M := M) (fun v => turingLe (v x) (v y)) :=
  dand (dbinary x) (dand (dbinary y) (drecursiveIn x y))

theorem ddegreeOf (d x : α) :
    Expressible (M := M) (fun v => degreeOf (v d) (v x)) :=
  dand (dbinary x) (dall (diff (dmem (.inr ()) (.inl d)) (dand (dturingLe (.inr ()) (.inl x)) (dturingLe (.inl x) (.inr ())))))

theorem ddegree (d : α) :
    Expressible (M := M) (fun v => degree (v d)) :=
  dex (ddegreeOf (.inl d) (.inr ()))

theorem dabove (d b : α) :
    Expressible (M := M) (fun v => above (v d) (v b)) :=
  dex (dand (dmem (.inr ()) (.inl d)) (dturingLe (.inl b) (.inr ())))

theorem dinterleave (j c r : α) :
    Expressible (M := M) (fun v => interleave (v j) (v c) (v r)) :=
  dand (dbinary j) (dand (dbinary c) (dand (dbinary r) (dall (dimp (dnat (.inr ())) (dex (dex (dand (dadd (.inl (.inl (.inr ()))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dsucc (.inl (.inr ())) (.inr ())) (dall (dand (diff (dapp (.inl (.inl (.inl (.inl j)))) (.inl (.inl (.inr ()))) (.inr ())) (dapp (.inl (.inl (.inl (.inl c)))) (.inl (.inl (.inl (.inr ())))) (.inr ()))) (diff (dapp (.inl (.inl (.inl (.inl j)))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inl (.inl r)))) (.inl (.inl (.inl (.inr ())))) (.inr ())))))))))))))

theorem daboveJoin (d c r : α) :
    Expressible (M := M) (fun v => aboveJoin (v d) (v c) (v r)) :=
  dex (dand (dinterleave (.inr ()) (.inl c) (.inl r)) (dabove (.inl d) (.inr ())))

end IU822Internal.Code

