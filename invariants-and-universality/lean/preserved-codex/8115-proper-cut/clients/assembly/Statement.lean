import CohenAssembly.Theorem
open IU823FO IU821FO IU8114
universe u
example (M : Model.{u}) (ad : AD M) (B : Real M) :
    ∃ D, Dense D ∧ ∀ G, AllOpen D G →
      ∃ E, Small E ∧ ∀ r, ¬AllOpen E r → ∀ V s,
        TLe V (join (join B G) r) →
        TLe s (join (join B G) r) →
        MartinLof (jump (jump V)) s →
        TLe (join B G) (join V s) →
        TLe G (join (jump (jump V)) B) :=
  CohenAssembly.hidden_base ad B

#check CohenAssembly.hidden_base
#print axioms CohenAssembly.hidden_base
