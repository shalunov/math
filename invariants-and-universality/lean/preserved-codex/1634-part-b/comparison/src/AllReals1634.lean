import ProductAbstract1634
import PowerRestriction1634

/-! §16.3.4(b). The square with all Cantor reals as arguments.
Every input and target varies over arbitrary Boolean names. The two
labellings must preserve equality on every Boolean region. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

def unaryRespects (f : RealName B → RealName B) : B :=
  ⨅ x, ⨅ y, equal x y ⇨ equal (f x) (f y)

def realUniversal (F : Decoder B) : B :=
  respects F ⊓ ⨅ a : Decoder B, respects a ⇨
    ⨆ f : RealName B → RealName B, ⨆ g : RealName B → RealName B,
      (unaryRespects f ⊓ unaryRespects g) ⊓ ⨅ x, ⨅ y, equal (F (f x) (g y)) (a x y)

/-- Select the least matching representative. A pointwise arbitrary
choice of index partitions would not ensure local functionality. -/
private theorem first_indices [Nontrivial B] (hκ : ℵ₀ ≤ κ) (hp : Power B ℵ₀ κ) :
    ∃ (r : C κ → RealName B) (q : RealName B → Index B (C κ)),
      (∀ x i, (q x).piece i ≤ equal x (r i)) ∧ ∀ x y, equal x y ≤ (q x).agree (q y) := by
  obtain ⟨r,q₀,hq₀⟩ := power_enumerates hκ hp
  let earlier (x : RealName B) (i : C κ) := ⨆ j : Set.Iio i, equal x (r j.val)
  let d (x : RealName B) (i : C κ) := equal x (r i) ⊓ (earlier x i)ᶜ
  have cov (x : RealName B) (i : C κ) : equal x (r i) ≤ ⨆ j, d x j := by
    induction i using (wellFounded_lt (α := C κ)).induction with
    | h i ih =>
      have he : earlier x i ≤ ⨆ j, d x j := iSup_le fun j => ih j.val j.property
      calc
        _ = (equal x (r i) ⊓ earlier x i) ⊔ d x i := sup_inf_inf_compl.symm
        _ ≤ _ := sup_le (inf_le_right.trans he) (le_iSup (d x) i)
  have sep (x : RealName B) {i j : C κ} (h : i < j) : Disjoint (d x i) (d x j) := by
    have he : d x i ≤ earlier x j := inf_le_left.trans
      (le_iSup (fun t : Set.Iio j => equal x (r t.val)) ⟨i,h⟩)
    exact disjoint_compl_right.mono he inf_le_right
  let q (x : RealName B) : Index B (C κ) := {
    piece := d x
    total := top_unique ((q₀ x).total.ge.trans (iSup_le fun i => (hq₀ x i).trans (cov x i)))
    apart := fun _ _ h => (lt_or_gt_of_ne h).elim (sep x) (fun e => (sep x e).symm)
  }
  refine ⟨r,q,fun _ _ => inf_le_left,fun x y => ?_⟩
  rw [← inf_top_eq (equal x y),← (q x).total,inf_iSup_eq]
  refine iSup_mono fun i => le_inf inf_le_right (le_inf
    (eq_trans (eq_rev inf_le_left) (inf_le_right.trans inf_le_left)) ?_)
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iSup_iff.mpr
  intro j
  apply disjoint_iff_inf_le.mpr
  have he : (equal x y ⊓ (q x).piece i) ⊓ equal y (r j.val) ≤ earlier x i :=
    (eq_trans (inf_le_left.trans inf_le_left) inf_le_right).trans
      (le_iSup (fun t : Set.Iio i => equal x (r t.val)) j)
  exact (le_inf he (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le

private theorem respects_apply {F : Decoder B} {x y z w : RealName B} {p : B}
    (hF : p ≤ respects F) (hx : p ≤ equal x z) (hy : p ≤ equal y w) :
    p ≤ equal (F x y) (F z w) :=
  (le_inf le_rfl (le_inf hx hy)).trans (le_himp_iff.mp
    ((((hF.trans (iInf_le _ x)).trans (iInf_le _ z)).trans (iInf_le _ y)).trans (iInf_le _ w)))

/-- Universal on an indexed square implies universal on all real pairs,
using the named upper bound on the power set of ω. -/
theorem indexed_to_real [Nontrivial B] (hκ : ℵ₀ ≤ κ) (hp : Power B ℵ₀ κ) (F : Decoder B) :
    universal κ F ≤ realUniversal F := by
  obtain ⟨r,q,hr,hq⟩ := first_indices hκ hp
  let label (f : C κ → RealName B) (x : RealName B) := blend (q x) f
  have hlabel (f : C κ → RealName B) : (⊤ : B) ≤ unaryRespects (label f) :=
    le_iInf fun x => le_iInf fun y => le_himp_iff.mpr
      (inf_le_right.trans ((hq x y).trans (blend_congr _ _ f)))
  refine le_inf inf_le_left (le_iInf fun a => le_himp_iff.mpr ?_)
  let target (i j : C κ) := a (r i) (r j)
  let p := universal κ F ⊓ respects a
  have hc : p ≤ ⨆ f : C κ → RealName B, ⨆ g : C κ → RealName B,
      ⨅ i, ⨅ j, equal (F (f i) (g j)) (target i j) :=
    (inf_le_left.trans inf_le_right).trans (iInf_le _ target)
  apply (le_inf le_rfl hc).trans
  rw [inf_iSup_eq]
  refine iSup_le fun f => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun g => le_iSup_of_le (label f) (le_iSup_of_le (label g)
    (le_inf (le_top.trans (le_inf (hlabel f) (hlabel g))) (le_iInf fun x => le_iInf fun y => ?_)))
  let t := p ⊓ ⨅ i, ⨅ j, equal (F (f i) (g j)) (target i j)
  have split : t = ⨆ i, ⨆ j, t ⊓ ((q x).piece i ⊓ (q y).piece j) := by
    simp only [← inf_iSup_eq,Index.total,inf_top_eq]
  change t ≤ _
  rw [split]
  refine iSup_le fun i => iSup_le fun j => ?_
  let b := t ⊓ ((q x).piece i ⊓ (q y).piece j)
  have hF : b ≤ respects F :=
    inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have ha : b ≤ respects a := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hi : b ≤ (q x).piece i := inf_le_right.trans inf_le_left
  have hj : b ≤ (q y).piece j := inf_le_right.trans inf_le_right
  have he : b ≤ equal (F (f i) (g j)) (target i j) :=
    ((inf_le_left.trans inf_le_right).trans (iInf_le _ i)).trans (iInf_le _ j)
  exact eq_trans (respects_apply hF (hi.trans (blend_at _ f i)) (hj.trans (blend_at _ g j)))
    (eq_trans he (eq_rev (respects_apply ha (hi.trans (hr x i)) (hj.trans (hr y j)))))

/-- Any indexed target extends to an equality-respecting target on all
real pairs, via a family of pairwise forced distinct reals. -/
theorem real_to_indexed (r : C κ → RealName B)
    (hr : ∀ i j, i ≠ j → equal (r i) (r j) = ⊥) (F : Decoder B) :
    realUniversal F ≤ universal κ F := by
  refine le_inf inf_le_left (le_iInf fun a => ?_)
  have hs := le_himp_iff.mp ((show realUniversal F ≤ _ from inf_le_right).trans
    (iInf_le _ (extendSquare r a)))
  refine (le_inf le_rfl (le_top.trans (extendSquare_respects r a).ge)).trans
    (hs.trans (iSup_le fun f => iSup_le fun g => le_iSup_of_le (f ∘ r)
      (le_iSup_of_le (g ∘ r) (le_iInf fun i => le_iInf fun j => ?_))))
  rw [← extendSquare_at r hr a i j]
  exact (inf_le_right.trans (iInf_le _ (r i))).trans (iInf_le _ (r j))

theorem indexed_eq_real [Nontrivial B] (hκ : ℵ₀ ≤ κ) (hp : Power B ℵ₀ κ)
    (r : C κ → RealName B) (hr : ∀ i j, i ≠ j → equal (r i) (r j) = ⊥)
    (F : Decoder B) : universal κ F = realUniversal F :=
  le_antisymm (indexed_to_real hκ hp F) (real_to_indexed r hr F)

end IU1634.Borel
#print axioms IU1634.Borel.indexed_to_real
#print axioms IU1634.Borel.real_to_indexed
#print axioms IU1634.Borel.indexed_eq_real
