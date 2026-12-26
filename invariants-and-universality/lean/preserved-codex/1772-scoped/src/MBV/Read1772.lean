import MBV.Along1772
import MBV.Blocks1772

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
open scoped Classical
variable {P V W I : Type u} [Preorder P]
local notation "B" => PosetRO P

/-- An injection of a checked roster into an ambient neighborhood on a Boolean piece. -/
structure Fill (D : V → B) (W : Type u) where
  piece : B
  f : W → V → B
  total : ∀ x, piece ≤ ⨆ y, f x y ⊓ D y
  inj : ∀ x y z, x ≠ y → piece ⊓ f x z ⊓ f y z = ⊥
  single : ∀ x y z, y ≠ z → piece ⊓ f x y ⊓ f x z = ⊥

def lowerDegree (D : V → B) (W : Type u) : B := ⨆ a : Fill D W, a.piece

theorem MapAt.neighbor {c : B} {X H : BooleanSimpleGraph B V} {f : V → V → B}
    (h : MapAt c X H f) {s v x : V} (hv : c ≤ f s v) (hx : X.bit s x = ⊤) (z : V) :
    c ⊓ f x z ≤ H.bit v z := by
  have e := h.signs s x v z
  rw [inf_eq_left.mpr hv,hx,inf_top_eq] at e
  exact inf_eq_left.mp e.symm

theorem MapAt.lower {c : B} {X H : BooleanSimpleGraph B V} {f : V → V → B}
    (h : MapAt c X H f) {s v : V} (hv : c ≤ f s v) {e : W → V}
    (hi : Function.Injective e) (ha : ∀ x, X.bit s (e x) = ⊤) :
    c ≤ lowerDegree (H.bit v) W := by
  have ht (x : W) : c ≤ ⨆ y, f (e x) y ⊓ H.bit v y := by
    apply (le_inf le_rfl (h.total (e x))).trans
    rw [inf_iSup_eq]
    exact iSup_mono fun y => le_inf inf_le_right (h.neighbor hv (ha x) y)
  exact le_iSup (fun a : Fill (H.bit v) W => a.piece)
    ⟨c,fun x => f (e x),ht,fun x y z ne => h.inj _ _ z (hi.ne ne),fun x => h.unique (e x)⟩

/-- For the r-th neighbor s of the proposed root v, take the neighbors of s
other than v where s has degree #W. The upper test is built into the ports.
These labels depend only on the receiving graph and the indicated rosters. -/
def branchLabels (H : BooleanSimpleGraph B V) (v : V) (r : I) (W : Type u) :
    PartialLabels P V W where
  a i y := ⨆ s, (ports (H.bit v) I).atSlot r s ⊓ lowerDegree (H.bit s) W ⊓
    (ports (H.bit s) W).atSlot i y ⊓ (if y = v then ⊥ else ⊤)
  single i y z ne := by
    apply disjoint_iff_inf_le.2
    rw [iSup_inf_eq]
    refine iSup_le fun s => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun t => ?_
    rcases eq_or_ne s t with rfl|h
    · exact (inf_le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_right)).trans
        (disjoint_iff_inf_le.1 ((ports (H.bit s) W).single i y z ne))
    exact (inf_le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_left.trans (inf_le_left.trans inf_le_left))).trans
        (disjoint_iff_inf_le.1 ((ports (H.bit v) I).single r s t h))
  once y i j ne := by
    apply disjoint_iff_inf_le.2
    rw [iSup_inf_eq]
    refine iSup_le fun s => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun t => ?_
    rcases eq_or_ne s t with rfl|h
    · exact (inf_le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_right)).trans
        (disjoint_iff_inf_le.1 ((ports (H.bit s) W).once y i j ne))
    exact (inf_le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_left.trans (inf_le_left.trans inf_le_left))).trans
        (disjoint_iff_inf_le.1 ((ports (H.bit v) I).single r s t h))

variable {ρ : Cardinal.{u}}
local notation "A₀" => DeltaCount.Stage ρ

theorem read_branch {b : I → Cardinal.{u}}
    {G : ∀ i, BooleanSimpleGraph B (DeltaCount.Stage (b i))}
    {X H : BooleanSimpleGraph B A₀} (R : RootFrame b G X)
    (off : ∀ i x, R.leaf i x ≠ R.root) (i r : I) {c : B} {f : A₀ → A₀ → B}
    (h : MapAt c X H f) {v z : A₀} (hv : c ≤ f R.root v) (hz : c ≤ f (R.stem i) z)
    (hu : c ≤ upperDegree (H.bit z) (DeltaCount.Stage (b i)))
    (hs : c ≤ (ports (H.bit v) I).atSlot r z) :
    ∃ g, MapAt c (G i) ((branchLabels H v r (DeltaCount.Stage (b i))).traceGraph H) g := by
  let T := DeltaCount.Stage (b i)
  refine PartialLabels.read_map _ H (fun x => f (R.leaf i x)) (fun x => h.total _)
    (fun x => h.unique _) (fun x y w ne => h.inj _ _ w ((R.inj i).ne ne)) ?_ ?_
  · intro x y a d
    rw [← R.pattern i x y]
    exact h.signs _ _ _ _
  intro x y
  by_cases hy : y = v
  · subst y
    exact ((le_inf le_rfl (inf_le_left.trans hv)).trans (h.inj _ _ v (off i x)).le).trans bot_le
  have listed : c ⊓ f (R.leaf i x) y ≤ ⨆ j, (ports (H.bit z) T).atSlot j y := by
    rw [(ports (H.bit z) T).exactList]
    exact le_inf (inf_le_left.trans hu) (h.neighbor hz (R.from_stem i x) y)
  have lo : c ≤ lowerDegree (H.bit z) T := h.lower hz (R.inj i) (R.from_stem i)
  apply (le_inf inf_le_left listed).trans
  rw [inf_iSup_eq]
  apply iSup_mono
  intro j
  unfold branchLabels
  refine le_iSup_of_le z ?_
  rw [ite_eq_right hy,inf_top_eq]
  exact inf_le_inf (le_inf hs lo) le_rfl

#print axioms read_branch
end MixedBV
end
