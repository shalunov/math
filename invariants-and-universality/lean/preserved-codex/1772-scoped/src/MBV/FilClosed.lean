import MBV.FilStars
import MBV.FilFirst
import MBV.FilWalk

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

/-- Chosen stars, actual walk cuts and the first entry of every vertex. -/
structure GuestFilter (G : BooleanSimpleGraph B V) (k : Cardinal.{u}) (hr : ℵ₀ ≤ ρ)
    extends OrderedStars G hr where
  degree : ∀ x, (⨆ d, starDegree G x d) = ⊤
  atEntry : V → CardTail ρ k true → B
  hits : ∀ x, (⨆ i, atEntry x i) = ⊤
  one : ∀ x i j, i ≠ j → Disjoint (atEntry x i) (atEntry x j)
  inside : ∀ x i, atEntry x i ≤ walkCut port (entry i) x
  first : ∀ x i r, k ≤ r → r < entry i → Disjoint (atEntry x i) (walkCut port r x)

variable {hr : ℵ₀ ≤ ρ} {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}

theorem guest_filter (hsing : ρ.IsSingular) (hi : ℵ₀ ≤ k) (hk : k < ρ)
    (hs : ∃ a, k = succ a) {l : Levels ρ} (cap : Capped (P := P) l G) :
    Nonempty (GuestFilter (P := P) G k hsing.aleph0_le) := by
  obtain ⟨o⟩ := order_stars (P := P) hsing.aleph0_le G
  choose tag hits inside first one using fun x : V =>
    first_entry hsing hi hk hs (fun r => walkCut o.port r x)
      (walkCut_seed _ _ x.toOrd.property) (fun _ ha _ lim => walkCut_limit _ ha lim x)
  exact ⟨o,degreePart_cover cap,tag,hits,one,inside,first⟩

namespace GuestFilter
variable (F : GuestFilter (P := P) G k hr)

def cut (r : Cardinal.{u}) := walkCut F.port r

theorem seed {r : Cardinal.{u}} (x : V) (hx : x.toOrd.val < r.ord) : F.cut r x = ⊤ :=
  walkCut_seed _ _ hx

theorem full_cut (x : V) : F.cut ρ x = ⊤ := F.seed x x.toOrd.property

theorem size {r : Cardinal.{u}} (h : ℵ₀ ≤ r) : ShortMenu r (F.cut r) :=
  walkCut_small F.single h

theorem grows {r s : Cardinal.{u}} (h : r ≤ s) (x : V) : F.cut r x ≤ F.cut s x :=
  walkCut_mono _ h x

theorem continuous {r : Cardinal.{u}} (h : k < r) (hl : ∀ a < r, succ a < r) (x : V) :
    F.cut r x = ⨆ s : {s : Cardinal.{u} // k ≤ s ∧ s < r}, F.cut s.val x :=
  walkCut_limit _ h hl x

theorem chosen {r : Cardinal.{u}} (x a y : V) (ha : a.toOrd.val < r.ord) :
    F.cut r x ⊓ F.port x a y ≤ F.cut r y := walkCut_step _ x a y ha

theorem closed_at {r : Cardinal.{u}} (x y : V) (d : DegCode ρ) (hd : degValue d ≤ r) :
    F.cut r x ⊓ (starDegree G x d ⊓ G.bit x y) ≤ F.cut r y := by
  apply (inf_le_inf le_rfl (F.range x d y)).trans
  rw [inf_iSup_eq]
  refine iSup_le fun i => F.chosen x _ y ?_
  exact (starPos_rank hr d i).trans_lt (i.toOrd.property.trans_le (ord_le_ord.mpr hd))

theorem closed {r : Cardinal.{u}} (x y : V) :
    F.cut r x ⊓ upperDegree (G.bit x) (DeltaCount.Stage r) ⊓ G.bit x y ≤ F.cut r y := by
  rw [← top_inf_eq (F.cut r x),← F.degree x]
  simp only [iSup_inf_eq]
  refine iSup_le fun d => ?_
  by_cases h : degValue d ≤ r
  · exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (inf_le_inf (inf_le_left.trans inf_le_left) le_rfl)).trans (F.closed_at x y d h)
  exact (inf_le_left.trans ((inf_le_inf inf_le_left le_rfl).trans
    (disjoint_iff_inf_le.mp (degreePart_least _ _ _ (lt_of_not_ge h))))).trans bot_le

/-- If the earlier degree falls below the later entry, the edge is absent. -/
theorem no_cross (x y : V) (i j : I) (d : DegCode ρ) (lt : entry i < entry j)
    (hd : degValue d < entry j) :
    F.atEntry x i ⊓ F.atEntry y j ⊓ starDegree G x d ⊓ G.bit x y = ⊥ := by
  let r := max (entry i) (degValue d)
  have hxr : F.atEntry x i ≤ F.cut r x := (F.inside x i).trans (F.grows (le_max_left _ _) x)
  have off : Disjoint (F.atEntry y j) (F.cut r y) :=
    F.first y j r (i.property.1.trans (le_max_left _ _)) (max_lt lt hd)
  apply bot_unique
  apply le_trans _ (disjoint_iff_inf_le.mp off)
  refine le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) ?_
  apply le_trans _ (F.closed_at x y d (le_max_right _ _))
  exact le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hxr)))
    (inf_le_inf inf_le_right le_rfl)

#print axioms guest_filter
#print axioms size
#print axioms continuous
#print axioms closed
#print axioms no_cross
end GuestFilter
end MixedBV
end
