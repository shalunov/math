import DGModes

/-! At least one sixth of the physical cell addresses carry each
chart. A small exceptional set therefore cannot erase either test. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel

variable {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)

def byMode (b : Bool) := Finset.univ.filter fun c : B.Cell => switch B c = b

theorem share (h : 3 ≤ B.F.groups.val) (b : Bool) :
    B.cells ≤ 6*(byMode B b).card := by
  let G := Fin ((B.F.groups.val+1)/4)
  let U := Fin (Twist.blocks n a.q) × G × B.F.Block × (Fin s.val × Fin s.val)
  let f (z : U) : B.Cell := B.address (z.1,sampleGroup h b z.2.1,z.2.2)
  have hf : Injective f := by
    rintro ⟨d,g,v,xy⟩ ⟨d',g',v',xy'⟩ he
    have ha := B.address.injective he
    simp only [Prod.mk.injEq,(sample_injective h b).eq_iff] at ha
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ha
    rfl
  have hm : Fintype.card U ≤ (byMode B b).card := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn f _ hf.injOn
    intro z _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simp only [switch,group,f,symm_apply_apply]
    exact sample_mode h b _
  apply le_trans _ (Nat.mul_le_mul_left _ hm)
  have hh : B.cells = Fintype.card (Fin (Twist.blocks n a.q) × Fin B.F.groups.val × B.F.Block × (Fin s.val × Fin s.val)) :=
    (Fintype.card_fin _).symm.trans (Fintype.card_congr B.address).symm
  rw [hh]
  simp only [U,G,Fintype.card_prod,Fintype.card_fin]
  have hg : B.F.groups.val ≤ 6*((B.F.groups.val+1)/4) := by omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg)).trans ?_
  apply le_of_eq
  ring

theorem useful_mode (h : 3 ≤ B.F.groups.val) {good : B.Cell → Prop}
    (bad : Finset B.Cell) (hb : 6*bad.card < B.cells)
    (hg : ∀ c, c ∉ bad → good c) (b : Bool) :
    ∃ c : B.Cell, switch B c = b ∧ good c := by
  have hf : ¬byMode B b ⊆ bad := fun hs =>
    hb.not_ge ((share B h b).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hs)))
  obtain ⟨c,hc,he⟩ := Finset.not_subset.mp hf
  exact ⟨c,(Finset.mem_filter.mp hc).2,hg c he⟩

end ToralAbC.Nested.DualGauge
