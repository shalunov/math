import MBV.FilFrame

/-! Match the ambient host neighborhood using the exact degree of its preimage. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround
variable {P W : Type u} [Preorder P]
local notation "B" => PosetRO P

/-- Read each occupied host slot in the guest's exact enumeration.
No surjectivity of the host's slot list onto the index set is needed. -/
theorem reverse_of_degreePart {G H : BooleanSimpleGraph B W} {x v : W} {c : B}
    {b : Cardinal.{u}} (hc : c ≤ degreePart (G.bit x) b)
    (hu : upperDegree (H.bit v) (DeltaCount.Stage b) = ⊤) :
    ReverseNeighbors c G H x v := by
  let T := DeltaCount.Stage b
  let p := ports (H.bit v) T
  obtain ⟨F,single,once,row,col⟩ := exact_enumeration (D := G.bit x) (r := b) (c := c)
    (hc.trans inf_le_left) (fun a ha => (degreePart_least (G.bit x) b a ha).mono_left hc)
  let g (y z : W) := ⨆ i, p.atSlot i y ⊓ F i z
  refine ⟨g,?_,?_,?_⟩
  · intro y
    have hp : (⨆ i, p.atSlot i y) = H.bit v y := by rw [p.exactList,hu,top_inf_eq]
    rw [← hp,inf_iSup_eq]
    apply iSup_le
    intro i
    rw [← row i,iSup_inf_eq]
    apply iSup_mono
    intro z
    exact le_inf (le_iSup_of_le i (le_inf inf_le_right inf_le_left))
      (inf_le_left.trans ((le_iSup (fun j => F j z) i).trans ((col z).le.trans inf_le_right)))
  · intro y y' z ne
    apply bot_unique
    apply (inf_le_inf inf_le_right le_rfl).trans
    unfold g
    rw [iSup_inf_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    apply disjoint_iff_inf_le.mp
    rcases eq_or_ne i j with rfl | hn
    · exact (p.single i y y' ne).mono inf_le_left inf_le_left
    exact (once z i j hn).mono inf_le_right inf_le_right
  · intro y z z' ne
    apply bot_unique
    apply (inf_le_inf inf_le_right le_rfl).trans
    unfold g
    rw [iSup_inf_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    apply disjoint_iff_inf_le.mp
    rcases eq_or_ne i j with rfl | hn
    · exact (single i z z' ne).mono inf_le_right inf_le_right
    exact (p.once y i j hn).mono inf_le_left inf_le_left

#check reverse_of_degreePart
#print axioms reverse_of_degreePart
end MixedBV
end
