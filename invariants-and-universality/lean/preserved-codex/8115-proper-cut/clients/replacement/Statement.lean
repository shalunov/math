import CohenCut.Theorem
open IU823FO IU821FO IU8111 IU8114 RR.Internal CohenCut
universe u
variable {M : Model.{u}}

example (ad : AD M) (_dc : DC M) (A : Real M) :
    ∃ b, ∀ y, TLe b y →
      ∃ H : M.obj, (∀ i, KCut A y (entry M H i)) ∧
        ∀ i j, i ≠ j → degree (entry M H i) ≠ degree (entry M H j) ∧
          degree (join (entry M H i) (entry M H j)) = degree y :=
  many_cuts ad A

example (A y K : Real M)
    (a : TLe A K ∧ TLe K y ∧ ¬TLe y K ∧ ∃ B G, degree B = degree K ∧
      degree (join B G) = degree y ∧
      (∀ U, TLe U B → ∀ i, CohenAssembly.regular (OpenAt U i) G) ∧
      ∃ E, Small E ∧ ∀ r, ¬AllOpen E r →
        ∀ V s, TLe V (join (join B G) r) → TLe s (join (join B G) r) →
          MartinLof (jump (jump V)) s → TLe (join B G) (join V s) →
          TLe G (join (jump (jump V)) B))
    (x : Real M) (z : degree x = degree y ∨ ∃ r, ArithmeticRandom y r ∧ degree x = degree (join y r))
    (V s : Real M) (p : degree x = degree (join V s)) (u : MartinLof (jump (jump V)) s) :
    degree (jump (jump (join V K))) = degree (join (jump (jump V)) K) ∧
    degree (join (jump (jump V)) K) = degree (join (jump (jump V)) y) ∧
    degree (join (jump (jump V)) y) = degree (jump (jump (join V y))) ∧
    (degree (join V y) = degree x →
      degree (join (jump (jump V)) K) = degree (jump (jump x)) ∧
      degree (join (jump (jump V)) K) = degree (join (jump (jump V)) s) ∧
      MartinLof (jump (jump V)) s) ∧
    (¬TLe y V → ¬TLe K (jump (jump V))) :=
  theorem_8_11_5 A y K a x z V s p u

#check CohenCut.many_cuts
#check CohenCut.theorem_8_11_5
#print axioms CohenCut.many_cuts
#print axioms CohenCut.theorem_8_11_5
#print CohenCut.KCut
#print CohenCut.OneGeneric
#print CohenCut.conull
#print CohenCut.recovers
#print CohenCut.ArithmeticRandom
#print CohenCut.Arith
#print CohenCut.levelTruth
#print CohenCut.Many
