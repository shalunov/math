import IU892SectionArray
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

variable (ad : AD w)
include hc hm ad in
theorem above_cheap {d p q m : N B} (d0 : 0 < d) (pq : p < q) (m0 : 0 < m)
    (bb : BorelSet b c w) (bd : Budget mu b (threshold q (plus d d)).v)
    (gs : Graph s m.v) (gt : Graph t m.v)
    (ev : ∀ i E, Get s i E → Cheap mu E x n c w d.v → ∃ a, Get t i a ∧ x ∈ₘ a)
    (good : ∀ y, y ∈ₘ c → ¬ y ∈ₘ b → ∃ r, Child r x n y c ∧
      Above s r (tri3 (times q (plus d d))).v (threshold q (plus d d)).v w) :
    Above t x p.v q.v w := by
  obtain ⟨F,g,f,h,j⟩ := section_array Z hw hc hm ad d0
    (IU823FO.llt (IU823FO.zle _) pq) x n bb bd gs
  obtain ⟨a,T,u,v,r,l,z,k,e⟩ := count_split Z hw gt x
  have sub : Sub T m.v := fun _ t => ((l _).mp t).1
  refine ⟨a,u.v,m.v,gt,r,u.ok,z,(rat_cmp Z hw p q u m).mpr (hit_count e ?_ pq)⟩
  apply finite_markov Z hw hc hm (b:=plus d d) m0 g f sub k
  · intro i Y it o
    obtain ⟨E,y⟩ := gs.2.1 i (sub i it)
    exact h _ _ _ o y (fun ch => ((l _).mp it).2 ((r i).mpr (ev i E y ch)))
  intro y yc
  by_cases yb : y ∈ₘ b
  · refine ⟨(0 : N B).v,fun _ _ _ u p => ((j _ _ _ u p).1 yb).elim,0,card_identity Z _,?_⟩
    rw [time_zero]
    exact IU823FO.zle _
  obtain ⟨v',o,a'⟩ := good y yc yb
  obtain ⟨K,d',s'⟩ := misses_above Z hw gs a'
  refine ⟨K,?_,s'⟩
  intro i Y it t m
  obtain ⟨E,u⟩ := gs.2.1 _ (sub _ it)
  exact d' _ _ u ((j _ _ _ t m).2 E v' u o)

#check above_cheap
#print axioms above_cheap
end IU892Transfer
