import MBV.FilReceiver
import MBV.FilExact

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
section
variable {W : Type u} {c : PosetRO P} {G H : BooleanSimpleGraph (PosetRO P) W}
   {x v : W} {f : W → W → PosetRO P}

/-- Read every local cardinal bound through the reverse injection,
including bounds on stars which vary with the Boolean piece. -/
theorem ReverseNeighbors.read_bound (h : ReverseNeighbors c G H x v) (T : Type u) :
    c ⊓ upperDegree (G.bit x) T ≤ upperDegree (H.bit v) T := by
  obtain ⟨g,hg,hi,_⟩ := h
  let t := ports (G.bit x) T
  let d := c ⊓ upperDegree (G.bit x) T
  let F (i : T) (y : W) := ⨆ z, c ⊓ g y z ⊓ t.atSlot i z
  have single (i : T) (y w : W) (ne : y ≠ w) : Disjoint (F i y) (F i w) := by
    apply disjoint_iff_inf_le.mpr
    unfold F
    rw [iSup_inf_eq]
    refine iSup_le fun z => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun a => ?_
    rcases eq_or_ne z a with rfl|diff
    · exact (inf_le_inf inf_le_left (inf_le_left.trans inf_le_right)).trans_eq (hi y w _ ne)
    exact (inf_le_inf inf_le_right inf_le_right).trans (disjoint_iff_inf_le.mp (t.single i _ _ diff))
  have cover (y : W) : d ⊓ H.bit v y ≤ ⨆ i, F i y := by
    apply (le_inf inf_le_left ((inf_le_inf inf_le_left le_rfl).trans (hg y))).trans
    rw [inf_iSup_eq]
    refine iSup_le fun z => ?_
    have sub : d ⊓ (g y z ⊓ G.bit x z) ≤ c ⊓ g y z ⊓ (⨆ i, t.atSlot i z) := by
      rw [t.exactList]
      exact le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_inf inf_le_right inf_le_right)
    apply sub.trans
    rw [inf_iSup_eq]
    exact iSup_mono fun i => le_iSup (fun a => c ⊓ g y a ⊓ t.atSlot i a) z
  exact le_iSup (fun a : LocalList (H.bit v) T => a.piece) ⟨d,F,single,cover⟩

/-- The forward map on neighbors is exactly the original embedding. -/
theorem MapAt.forward_star (h : MapAt c G H f) (x v : W) :
    ReverseNeighbors (c ⊓ f x v) H G v x := by
  refine ⟨f,?_,?_,?_⟩
  · intro y
    have le : c ⊓ f x v ≤ ⨆ w, f y w := inf_le_left.trans (h.total y)
    rw [← inf_eq_left.mpr le, inf_iSup_eq, iSup_inf_eq]
    apply iSup_mono
    intro w
    rw [h.signs]
    exact inf_le_inf inf_le_right le_rfl
  · intro y z i ne
    exact bot_unique ((inf_le_inf (inf_le_inf inf_le_left le_rfl) le_rfl).trans_eq (h.inj _ _ i ne))
  · intro y i j ne
    exact bot_unique ((inf_le_inf (inf_le_inf inf_le_left le_rfl) le_rfl).trans_eq (h.unique y _ _ ne))

theorem ValMapAt.equal_bounds (h : ValMapAt c G H f) (x v : W) (T : Type u) :
    c ⊓ f x v ⊓ upperDegree (G.bit x) T = c ⊓ f x v ⊓ upperDegree (H.bit v) T :=
  (le_inf inf_le_left ((h.2 x v).read_bound T)).antisymm
    (le_inf inf_le_left ((h.1.forward_star x v).read_bound T))

theorem ValMapAt.equal_degree (h : ValMapAt c G H f) (x v : W) (r : Cardinal.{u}) :
    c ⊓ f x v ⊓ degreePart (G.bit x) r = c ⊓ f x v ⊓ degreePart (H.bit v) r := by
  let d := c ⊓ f x v
  let below (D : W → B) := ⨆ a : Iio r, upperDegree D (DeltaCount.Stage a.val)
  have eq : d ⊓ below (G.bit x) = d ⊓ below (H.bit v) := by
    unfold below
    rw [inf_iSup_eq,inf_iSup_eq]
    exact iSup_congr fun a => h.equal_bounds x v (DeltaCount.Stage a.val)
  have comp (D : W → B) : d ⊓ (d ⊓ below D)ᶜ = d ⊓ (below D)ᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  have he := congrArg (fun b => d ⊓ bᶜ) eq
  rw [comp,comp] at he
  unfold degreePart
  rw [inf_inf_distrib_left, inf_inf_distrib_left (c ⊓ f x v) (upperDegree (H.bit v) _)]
  exact congrArg₂ (· ⊓ ·) (h.equal_bounds x v (DeltaCount.Stage r)) he
end

#print axioms ReverseNeighbors.read_bound
#print axioms MapAt.forward_star
#print axioms ValMapAt.equal_bounds
#print axioms ValMapAt.equal_degree
end MixedBV
end
