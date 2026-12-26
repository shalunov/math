import IU822Code

namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]


theorem dpairSet (p x y : α) :
    Expressible (M := M) (fun v => pairSet (v p) (v x) (v y)) :=
  dall (diff (dmem (.inr ()) (.inl p)) (dor (deq (.inr ()) (.inl x)) (deq (.inr ()) (.inl y))))

theorem dorderedPair (p x y : α) :
    Expressible (M := M) (fun v => orderedPair (v p) (v x) (v y)) :=
  dex (dex (dand (dpairSet (.inl (.inr ())) (.inl (.inl x)) (.inl (.inl x))) (dand (dpairSet (.inr ()) (.inl (.inl x)) (.inl (.inl y))) (dpairSet (.inl (.inl p)) (.inl (.inr ())) (.inr ())))))

theorem dsub (x y : α) :
    Expressible (M := M) (fun v => sub (v x) (v y)) :=
  dall (dimp (dmem (.inr ()) (.inl x)) (dmem (.inr ()) (.inl y)))

theorem dzero (x : α) :
    Expressible (M := M) (fun v => zero (v x)) :=
  dall (dnot (dmem (.inr ()) (.inl x)))

theorem dsucc (x y : α) :
    Expressible (M := M) (fun v => succ (v x) (v y)) :=
  dall (diff (dmem (.inr ()) (.inl y)) (dor (dmem (.inr ()) (.inl x)) (deq (.inr ()) (.inl x))))

theorem dinductiveSet (a : α) :
    Expressible (M := M) (fun v => inductiveSet (v a)) :=
  dand (dex (dand (dzero (.inr ())) (dmem (.inr ()) (.inl a)))) (dall (dimp (dmem (.inr ()) (.inl a)) (dex (dand (dsucc (.inl (.inr ())) (.inr ())) (dmem (.inr ()) (.inl (.inl a)))))))

theorem domega (w : α) :
    Expressible (M := M) (fun v => omega (v w)) :=
  dand (dinductiveSet w) (dall (dimp (dinductiveSet (.inr ())) (dsub (.inl w) (.inr ()))))

theorem dnat (x : α) :
    Expressible (M := M) (fun v => nat (v x)) :=
  dex (dand (domega (.inr ())) (dmem (.inl x) (.inr ())))

theorem dbit (x : α) :
    Expressible (M := M) (fun v => bit (v x)) :=
  dor (dzero x) (dex (dand (dzero (.inr ())) (dsucc (.inr ()) (.inl x))))

theorem dapp (f x y : α) :
    Expressible (M := M) (fun v => app (v f) (v x) (v y)) :=
  dex (dand (dorderedPair (.inr ()) (.inl x) (.inl y)) (dmem (.inr ()) (.inl f)))

theorem dgraph (f a b : α) :
    Expressible (M := M) (fun v => graph (v f) (v a) (v b)) :=
  dand (dall (dimp (dmem (.inr ()) (.inl f)) (dex (dex (dand (dmem (.inl (.inr ())) (.inl (.inl (.inl a)))) (dand (dmem (.inr ()) (.inl (.inl (.inl b)))) (dorderedPair (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())))))))) (dall (dimp (dmem (.inr ()) (.inl a)) (duniq (dapp (.inl (.inl f)) (.inl (.inr ())) (.inr ())))))

theorem disTwo (t : α) :
    Expressible (M := M) (fun v => isTwo (v t)) :=
  dall (diff (dmem (.inr ()) (.inl t)) (dbit (.inr ())))

theorem dbinary (r : α) :
    Expressible (M := M) (fun v => binary (v r)) :=
  dex (dex (dand (domega (.inl (.inr ()))) (dand (disTwo (.inr ())) (dgraph (.inl (.inl r)) (.inl (.inr ())) (.inr ())))))

theorem dbaire (z : α) :
    Expressible (M := M) (fun v => baire (v z)) :=
  dex (dand (domega (.inr ())) (dgraph (.inl z) (.inr ()) (.inr ())))

theorem dadd (x y z : α) :
    Expressible (M := M) (fun v => add (v x) (v y) (v z)) :=
  dex (dex (dex (dex (dand (domega (.inl (.inl (.inl (.inr ()))))) (dand (dmem (.inl (.inl (.inl (.inl x)))) (.inl (.inl (.inl (.inr ()))))) (dand (dmem (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inl (.inr ()))))) (dand (dmem (.inl (.inl (.inl (.inl z)))) (.inl (.inl (.inl (.inr ()))))) (dand (dsucc (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inr ())))) (dand (dzero (.inl (.inr ()))) (dand (dgraph (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inr ()))))) (dand (dapp (.inr ()) (.inl (.inr ())) (.inl (.inl (.inl (.inl x))))) (dand (dapp (.inr ()) (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inl (.inl z))))) (dall (dimp (dmem (.inr ()) (.inl (.inl (.inl (.inl (.inl y)))))) (dex (dex (dex (dand (dsucc (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ()))) (.inr ())) (dsucc (.inl (.inr ())) (.inr ()))))))))))))))))))))))

theorem dmul (x y z : α) :
    Expressible (M := M) (fun v => mul (v x) (v y) (v z)) :=
  dex (dex (dex (dex (dand (domega (.inl (.inl (.inl (.inr ()))))) (dand (dmem (.inl (.inl (.inl (.inl x)))) (.inl (.inl (.inl (.inr ()))))) (dand (dmem (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inl (.inr ()))))) (dand (dmem (.inl (.inl (.inl (.inl z)))) (.inl (.inl (.inl (.inr ()))))) (dand (dsucc (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inr ())))) (dand (dzero (.inl (.inr ()))) (dand (dgraph (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inr ()))))) (dand (dapp (.inr ()) (.inl (.inr ())) (.inl (.inr ()))) (dand (dapp (.inr ()) (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inl (.inl z))))) (dall (dimp (dmem (.inr ()) (.inl (.inl (.inl (.inl (.inl y)))))) (dex (dex (dex (dand (dsucc (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ()))) (.inr ())) (dadd (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl x)))))))) (.inr ()))))))))))))))))))))))

end IU822Internal.Code

