import M3Branch1634
import AllReals1634

/-! The same finite table reader handles two kinds of names.
A covering roster may repeat reals, while a separated roster may omit
some. Priority makes the first usable for input and the second for labels. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.FaceRead
open Cardinal IU1631 IU1632 IU1634.Borel
variable {B : Type} [CompleteBooleanAlgebra B] {κ : Cardinal.{0}} {n : ℕ}

abbrev MapN (B : Type) (n : ℕ) := (Fin n → RealName B) → RealName B

/-- Respect equality on every Boolean region, also for partial targets. -/
def Local (p : B) (D : MapN B n) : Prop :=
  ∀ (x y : Fin n → RealName B) (b : B), b ≤ p →
    (∀ i, b ≤ equal (x i) (y i)) → b ≤ equal (D x) (D y)

def slot (r : C κ → RealName B) (x : RealName B) (i : C κ) : B :=
  equal x (r i) ⊓ ⨅ j : Set.Iio i, (equal x (r j.val))ᶜ

theorem stable (r : C κ → RealName B) (x y : RealName B) (i : C κ) {b : B}
    (e : b ≤ equal x y) (h : b ≤ slot r x i) : b ≤ slot r y i := by
  refine le_inf (eq_trans (eq_rev e) (h.trans inf_le_left)) (le_iInf fun j => ?_)
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have hne : b ≤ (equal x (r j.val))ᶜ := (h.trans inf_le_right).trans (iInf_le _ j)
  exact (le_inf (eq_trans (inf_le_left.trans e) inf_le_right)
    (inf_le_left.trans hne)).trans inf_compl_eq_bot.le

theorem exclusive (r : C κ → RealName B) (x : RealName B) {i j : C κ} (h : i ≠ j) :
    Disjoint (slot r x i) (slot r x j) := by
  have aux {k l : C κ} (a : k < l) : Disjoint (slot r x k) (slot r x l) :=
    disjoint_compl_right.mono inf_le_left (inf_le_right.trans
      (iInf_le (fun t : Set.Iio l => (equal x (r t.val))ᶜ) ⟨k,a⟩))
  exact (lt_or_gt_of_ne h).elim aux (fun e => (aux e).symm)

theorem selected (r : C κ → RealName B) (x : RealName B)
    (q : Index B (C κ)) (hq : ∀ i, q.piece i ≤ equal x (r i)) :
    ∃ a : Index B (C κ), ∀ i, a.piece i = slot r x i := by
  suffices ht : (⨆ i, slot r x i) = ⊤ from
    ⟨⟨slot r x,ht,fun _ _ h => exclusive r x h⟩,fun _ => rfl⟩
  let miss := (⨆ i, slot r x i)ᶜ
  have avoid (i : C κ) : miss ≤ (equal x (r i))ᶜ := by
    induction i using (wellFounded_lt (α := C κ)).induction with
    | h i ih =>
      apply le_compl_iff_disjoint_right.mpr
      apply disjoint_iff_inf_le.mpr
      have hit : miss ⊓ equal x (r i) ≤ slot r x i :=
        le_inf inf_le_right (le_iInf fun j => inf_le_left.trans (ih j.val j.property))
      exact (le_inf (hit.trans (le_iSup _ i)) inf_le_left).trans inf_compl_eq_bot.le
  apply top_unique
  rw [← q.total]
  exact iSup_le fun i => (hq i).trans (compl_le_compl_iff_le.mp (avoid i))

theorem separated (r : C κ → RealName B)
    (hr : ∀ i j, i ≠ j → equal (r i) (r j) = ⊥) (x : RealName B) (i : C κ) :
    equal x (r i) ≤ slot r x i := by
  refine le_inf le_rfl (le_iInf fun j => le_compl_iff_disjoint_right.mpr ?_)
  exact disjoint_iff_inf_le.mpr ((eq_trans (eq_rev inf_le_left) inf_le_right).trans_eq
    (hr i j.val j.property.ne'))

def read (r : C κ → RealName B) (A : (Fin n → C κ) → RealName B) : MapN B n :=
  fun x k => ⨆ t : Fin n → C κ, (⨅ i, slot r (x i) (t i)) ⊓ A t k

theorem read_local (r : C κ → RealName B) (A : (Fin n → C κ) → RealName B) :
    Local ⊤ (read r A) := by
  intro x y b _ h
  have step (v w : Fin n → RealName B) (e : ∀ i, b ≤ equal (v i) (w i)) (k : ℕ) :
      b ⊓ read r A v k ≤ read r A w k := by
    unfold read
    rw [inf_iSup_eq]
    exact iSup_mono fun t => le_inf (le_iInf fun i => stable r _ _ _ (inf_le_left.trans (e i))
      ((inf_le_right.trans inf_le_left).trans (iInf_le _ i))) (inf_le_right.trans inf_le_right)
  exact le_iInf fun k => le_inf (le_himp_iff.mpr (step x y h k))
    (le_himp_iff.mpr (step y x (fun i => eq_rev (h i)) k))

theorem read_at (r : C κ → RealName B) (A : (Fin n → C κ) → RealName B)
    (x : Fin n → RealName B) (t : Fin n → C κ) {b : B}
    (h : ∀ i, b ≤ slot r (x i) (t i)) : b ≤ equal (read r A x) (A t) := by
  refine le_iInf fun k => le_inf (le_himp_iff.mpr ?_)
    (le_himp_iff.mpr (le_iSup_of_le t (inf_le_inf_right _ (le_iInf h))))
  unfold read
  rw [inf_iSup_eq]
  refine iSup_le fun z => ?_
  rcases eq_or_ne t z with rfl|hne
  · exact inf_le_right.trans inf_le_right
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact (le_inf (inf_le_left.trans (h i))
    ((inf_le_right.trans inf_le_left).trans (iInf_le _ i))).trans
      ((exclusive r (x i) hi).le_bot.trans bot_le)

end IU1634.FaceRead
