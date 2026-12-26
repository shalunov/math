import IU892RankPrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 870000
noncomputable section
namespace IU892Transfer
open IU.SmallTests
open IU823FO (N S V FnV graphOf bit)
open IU821FO (pow pow_pos)
universe u
variable {X : Type u} [L.Structure X] {w r s c d k H f x y a b : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw

theorem internal_graph {F : X → X} (h : IU823FO.V (IU823FO.base B) F)
    (dom : ∀ x, x ∈ₘ d → F x ∈ₘ c) :
    ∃ g, MapTo g d c ∧ ∀ x y, Get g x y → y = F x := by
  obtain ⟨g,hg⟩ := IU823FO.replace d ((V.root B).ord h)
  have eval {x y : X} (t : Get g x y) : x ∈ₘ d ∧ y = F x := by
    obtain ⟨z,hz,e⟩ := (hg _).mp ((atPair Z hw _ _ _).mpr t)
    obtain ⟨rfl,f'⟩ := IU823FO.op_inj (M:=B) e
    exact ⟨hz,f'⟩
  refine ⟨g,⟨⟨?_,?_,?_⟩,?_⟩,fun _ _ t => (eval t).2⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (hg z).mp hz
    exact ⟨_,_,hx,ordered Z hw _ _⟩
  · exact fun x hx => ⟨_,(atPair Z hw _ _ _).mp ((hg _).mpr ⟨x,hx,rfl⟩)⟩
  · exact fun _ _ _ t u => (eval t).2.trans (eval u).2.symm
  · intro x y t
    rw [(eval t).2]
    exact dom x (eval t).1

#print axioms internal_graph
end IU892Transfer
