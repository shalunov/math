import IU633Internal
import IU633VRect
open IU633
#check InvariantsUniversality.Chapter6.VRect.extract
#check InvariantsUniversality.Chapter6.VRect.cert_inj
#check InvariantsUniversality.Chapter6.VRect.cert_hits
#check InvariantsUniversality.Chapter6.VRect.rectangle
#check IU633.M.joint
#check IU633.M.decode
#check IU633.M.comparisons
#check IU633.M.index_least
#check IU633.M.compare_vec
#check IU633.M.before_asym
#check IU633.M.retained
#check IU633.M.rectangles
#check IU633.M.statement
universe u
variable {V : Type u} (m : M V)
example {K z o x y : V} (hk : m.ordinal K) (ho : m.r z o)
    (hx : m.sub x (m.index K z o)) (hy : m.sub y (m.index K z o)) :
    (x = y ∨ m.before m.order x y ∨ m.before m.order y x) ∧
    (m.before m.order x y → ¬ m.before m.order y x) :=
  ⟨m.compare_vec (m.index_least hk ho) (m.lex_asym m.asym (m.lex_asym m.asym m.asym)) hx hy,
   m.before_asym (m.index_least hk ho) hx hy⟩
example (N Q K A : V) : Prop := m.rectangles N Q K A
example (N Q K A P : V) : Prop := m.partition N K P → ∃ T, m.retained Q K A P T
