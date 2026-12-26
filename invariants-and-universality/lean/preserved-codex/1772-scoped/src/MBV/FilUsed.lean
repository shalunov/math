import MBV.FilBook

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "I" => CardTail ρ k true

variable {W : Type u} {H : FirstHost P ρ k W}
variable {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
  {f : DeltaCount.Stage ρ → W → PosetRO P}
def occupied (f : V → W → B) (w : W) : B := ⨆ x, f x w

/-- On the image of x, send each neighbor slot of x to the name
chosen for that neighbor. Inducedness gives the whole occupied star. -/
theorem Placed.star_upper (h : Placed H G f) (w : W) (x : V) :
    f x w ≤ upperDegree ((H.induced (occupied f)).bit w) (DeltaCount.Stage (H.val w)) := by
  let T := DeltaCount.Stage (H.val w)
  let t := ports (G.bit x) T
  let F (i : T) (a : W) := ⨆ y, t.atSlot i y ⊓ f y a
  have single (i : T) (a b : W) (ne : a ≠ b) : Disjoint (F i a) (F i b) := by
    apply disjoint_iff_inf_le.mpr
    unfold F
    rw [iSup_inf_eq]
    refine iSup_le fun y => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun z => ?_
    rcases eq_or_ne y z with rfl | hn
    · exact (inf_le_inf inf_le_right inf_le_right).trans (disjoint_iff_inf_le.mp (h.total.2 y a b ne))
    exact (inf_le_inf inf_le_left inf_le_left).trans (disjoint_iff_inf_le.mp (t.single i y z hn))
  have cov (a : W) : f x w ⊓ (H.induced (occupied f)).bit w a ≤ ⨆ i, F i a := by
    have z : (H.induced (occupied f)).bit w a ≤ (⨆ y, f y a) ⊓ H.graph.bit w a :=
      inf_le_inf inf_le_right le_rfl
    apply (inf_le_inf le_rfl z).trans
    rw [← inf_assoc,inf_iSup_eq,iSup_inf_eq]
    refine iSup_le fun y => ?_
    rw [← h.signs]
    have l : f x w ≤ upperDegree (G.bit x) T := (h.degree x w).trans inf_le_left
    have bound : f x w ⊓ f y a ⊓ G.bit x y ≤ (⨆ i, t.atSlot i y) ⊓ f y a :=
      le_inf ((inf_le_inf (inf_le_left.trans l) le_rfl).trans_eq (t.exactList y).symm)
        (inf_le_left.trans inf_le_right)
    apply bound.trans
    rw [iSup_inf_eq]
    exact iSup_mono fun i => le_iSup (fun z => t.atSlot i z ⊓ f z a) y
  exact le_iSup (fun a : LocalList ((H.induced (occupied f)).bit w) T => a.piece)
    ⟨f x w,F,single,cov⟩

theorem Placed.all_upper (h : Placed H G f) (w : W) :
    upperDegree ((H.induced (occupied f)).bit w) (DeltaCount.Stage (H.val w)) = ⊤ := by
  let A := (H.induced (occupied f)).bit w
  let T := DeltaCount.Stage (H.val w)
  have pos : occupied f w ≤ upperDegree A T := iSup_le (h.star_upper w)
  have neg : (occupied f w)ᶜ ≤ upperDegree A T := by
    have z (y : W) : (occupied f w)ᶜ ⊓ A y ≤ ⨆ _ : T, (⊥ : B) :=
      ((inf_le_inf le_rfl (inf_le_left.trans inf_le_left)).trans_eq (compl_inf_self _)).trans bot_le
    exact le_iSup (fun a : LocalList A T => a.piece)
      ⟨_,fun _ _ => ⊥,fun _ _ _ _ => disjoint_bot_left,z⟩
  exact top_unique ((show occupied f w ⊔ (occupied f w)ᶜ = ⊤ from sup_compl_eq_top).ge.trans (sup_le pos neg))

#print axioms Placed.star_upper
#print axioms Placed.all_upper
end MixedBV
end
