import MBV.FilKeep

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
variable {W : Type u} {θ : Cardinal.{u}} {H : FirstHost P ρ k W}
open scoped Classical
namespace ListBook
local notation "S" => DeltaCount.Stage
local notation "U" => Copies ρ k W
variable (K : ∀ i : CardTail ρ k true, ListBook H θ i)

namespace Choices
variable {K} {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
    {f : DeltaCount.Stage ρ → W → PosetRO P} (a : Choices K (occupied f))

def image (x : V) (v : U) := f x v.2.1 ⊓ a.read v

theorem image_total (h : Placed H G f) : Functional a.image := by
  constructor
  · intro x
    apply top_unique
    apply (h.total.1 x).ge.trans
    apply iSup_le
    intro y
    have eq : f x y = ⨆ j, f x y ⊓ a.pick (H.node y) y j := by
      rw [← inf_iSup_eq,(a.funs _).1,inf_top_eq]
    rw [eq]
    apply iSup_le
    intro j
    exact le_iSup_of_le (⟨H.node y,y,j⟩ : U) (by simp [image,read])
  · rintro x ⟨i,y,j⟩ ⟨l,z,m⟩ ne
    rcases eq_or_ne y z with rfl|diff
    · by_cases ei : H.node y = i
      · by_cases el : H.node y = l
        · subst l i
          have nj : j ≠ m := by
            intro eq
            subst m
            exact ne rfl
          simp only [image,read,ite_true]
          exact ((a.funs _).2 y j m nj).mono inf_le_right inf_le_right
        simp [image,read,el]
      simp [image,read,ei]
    exact (h.total.2 x y z diff).mono inf_le_left inf_le_left

theorem image_live (x : V) (v : U) : a.image x v ≤ occupied f v.2.1 ⊓ a.read v :=
  inf_le_inf (le_iSup (fun z => f z v.2.1) x) le_rfl

theorem image_signs (hi : ℵ₀ ≤ θ) (hk : θ < k) (hs : #I ≤ k) (h : Placed H G f)
    (x y : V) (v w : U) :
    a.image x v ⊓ a.image y w ⊓ G.bit x y =
    a.image x v ⊓ a.image y w ⊓ (trimmed K).bit v w := by
  let c := a.image x v ⊓ a.image y w
  have cv : c ≤ occupied f v.2.1 ⊓ a.read v := inf_le_left.trans (a.image_live x v)
  have cw : c ≤ occupied f w.2.1 ⊓ a.read w := inf_le_right.trans (a.image_live y w)
  have smaller : c ≤ f x v.2.1 ⊓ f y w.2.1 := inf_le_inf inf_le_left inf_le_left
  have eq := congrArg (c ⊓ ·) (h.signs x y v.2.1 w.2.1)
  rw [← inf_assoc c _ (G.bit x y),← inf_assoc c _ (H.graph.bit _ _),inf_eq_left.mpr smaller] at eq
  change c ⊓ G.bit x y = _
  rw [eq]
  apply le_antisymm
  · refine le_inf inf_le_left (le_inf ?_ ?_)
    · exact inf_le_left.trans (le_inf (cv.trans (a.retained hi hk hs h.all_upper v))
        (cw.trans (a.retained hi hk hs h.all_upper w)))
    apply le_trans _ (a.survive v w)
    exact le_inf (inf_le_left.trans (le_inf (cv.trans inf_le_right) (cw.trans inf_le_right)))
      (inf_le_inf (le_inf (cv.trans inf_le_left) (cw.trans inf_le_left)) le_rfl)
  exact inf_le_inf le_rfl (inf_le_right.trans inf_le_right)
end Choices

theorem lift_universal (hi : ℵ₀ ≤ θ) (hk : θ < k) (hs : #I ≤ k)
    (hr : ρ.IsSingular) (hkρ : k < ρ) {l : Levels ρ} (hu : FirstUniversal H l) :
    LiftUniversal (liftHost K hr.aleph0_le hkρ.le) l := by
  intro G cap
  obtain ⟨f,h⟩ := hu G cap
  obtain ⟨a⟩ := make_choices K (occupied f) h.all_upper
  exact ⟨a.image,a.image_total h,fun x y z ne => (h.inj x y z.2.1 ne).mono inf_le_left inf_le_left,
    a.image_signs hi hk hs h,fun x v => inf_le_left.trans (h.degree x v.2.1)⟩

#print axioms Choices.image_total
#print axioms Choices.image_signs
#print axioms lift_universal
end ListBook
end MixedBV
end
