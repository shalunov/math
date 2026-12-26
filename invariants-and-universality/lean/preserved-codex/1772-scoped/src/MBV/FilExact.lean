import MBV.FilClosed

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
namespace GuestFilter
variable {hr : ℵ₀ ≤ ρ} {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
  (F : GuestFilter G k hr)

/-- A list of length r covers the cut, and an initial block of r distinct
vertices belongs to it outright. Both maps have the very same cut. -/
theorem exact_size {r : Cardinal.{u}} (hi : ℵ₀ ≤ r) (h : r ≤ ρ) :
    ShortMenu r (F.cut r) ∧
    ∃ e : DeltaCount.Stage r ↪ V, ∀ a, F.cut r (e a) = ⊤ := by
  let e (a : DeltaCount.Stage r) : V :=
    Ordinal.ToType.mk ⟨a.toOrd.val,a.toOrd.property.trans_le (ord_le_ord.mpr h)⟩
  have rank (a : DeltaCount.Stage r) : (e a).toOrd.val = a.toOrd.val := by
    simp only [e,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]
  have inj : Function.Injective e := by
    intro a b eq
    apply Ordinal.ToType.mk.symm.injective
    exact Subtype.ext ((rank a).symm.trans ((congrArg (fun x : V => x.toOrd.val) eq).trans (rank b)))
  exact ⟨F.size hi,⟨e,inj⟩,fun a => F.seed (e a) ((rank a).trans_lt a.toOrd.property)⟩

/-- On the degree piece every permitted slot gives a neighbor inside
the same cut. Single and once from OrderedStars give distinct choices. -/
theorem exact_star (r : Cardinal.{u}) (x : V) (d : DegCode ρ)
    (i : DeltaCount.Stage (degValue d)) (hi : i.toOrd.val < r.ord) :
    F.cut r x ⊓ starDegree G x d ≤
      ⨆ y, F.port x (starPos hr d i) y ⊓ G.bit x y ⊓ F.cut r y := by
  apply le_trans (inf_le_inf le_rfl (F.full x d i))
  rw [inf_iSup_eq]
  exact iSup_mono fun y => le_inf (inf_le_right.trans (le_inf le_rfl (F.live _ _ _)))
    (F.chosen x _ y ((starPos_rank hr d i).trans_lt hi))
end GuestFilter

/-- The original guest agrees with the filtered matrix on the given
context, even for a name which need not be a graph off that context. -/
theorem CapName.filtration {l : Levels ρ} {X : N} {c : B} (cap : CapName l X c)
    (hr : ρ.IsSingular) (hi : ℵ₀ ≤ k) (hk : k < ρ) (hs : ∃ a, k = succ a) :
    let L := ordLabel ρ.ord
    ∃ G : BooleanSimpleGraph B V, Capped l G ∧ c ≤ beq X (G.readGraph L) ∧
      (∀ x y, G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X) ∧
      ∃ F : GuestFilter G k hr.aleph0_le,
        (∀ r, k ≤ r → r ≤ ρ → ShortMenu r (F.cut r) ∧
          ∃ e : DeltaCount.Stage r ↪ V, ∀ a, F.cut r (e a) = ⊤) ∧
        (∀ r, k < r → (∀ a < r, succ a < r) → ∀ x,
          F.cut r x = ⨆ s : {s : Cardinal.{u} // k ≤ s ∧ s < r}, F.cut s.val x) ∧
        (∀ r x y, F.cut r x ⊓ upperDegree (G.bit x) (DeltaCount.Stage r) ⊓ G.bit x y ≤ F.cut r y) ∧
        ∀ x, F.cut ρ x = ⊤ := by
  obtain ⟨G,hG,eq,read⟩ := cap.normalized
  obtain ⟨F⟩ := guest_filter hr hi hk hs hG
  exact ⟨G,hG,eq,read,F,fun _ lo le => F.exact_size (hi.trans lo) le,
    fun _ lt lim => F.continuous lt lim,fun _ => F.closed,F.full_cut⟩

#print axioms GuestFilter.exact_size
#print axioms GuestFilter.exact_star
#print axioms CapName.filtration
end MixedBV
end
