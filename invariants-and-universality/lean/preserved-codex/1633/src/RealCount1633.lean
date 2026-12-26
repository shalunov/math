import API1633

/-! §16.3.3. Nice real names and the internal upper bound on the continuum.
The size bound on B comes from the labelled deciding antichains in §16.3.1.
An external injection into the roster alone need not respect local equality.
Use the first matching stream on each Boolean piece. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633
open Cardinal IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

omit [CompleteBooleanAlgebra B] in
theorem realNameBound (hp : κ ^ ℵ₀ = κ) (h : #B ≤ κ) : #(RealName B) ≤ κ := by
  rw [RealName, mk_arrow, lift_uzero, mk_nat, lift_aleph0]
  exact (power_le_power_right h).trans_eq hp

namespace RealCount

def coincide (x y : RealName B) : B := ⨆ q : {q : B // Agree q x y}, q.val

theorem restrictAgree {p q : B} {x y : RealName B} (h : Agree p x y) (hle : q ≤ p) :
    Agree q x y := by
  intro n
  calc
    q ⊓ x n = (q ⊓ p) ⊓ x n := by rw [inf_eq_left.mpr hle]
    _ = q ⊓ y n := by rw [inf_assoc, h n, ← inf_assoc, inf_eq_left.mpr hle]

theorem below {p : B} {x y : RealName B} : p ≤ coincide x y ↔ Agree p x y := by
  constructor
  · intro h
    refine restrictAgree ?_ h
    intro n
    rw [coincide, iSup_inf_eq, iSup_inf_eq]
    exact iSup_congr fun q => q.property n
  · exact fun h => le_iSup (fun q : {q : B // Agree q x y} => q.val) ⟨p,h⟩

theorem changeLeft {p : B} {x y : RealName B} (h : Agree p x y) (z : RealName B) :
    p ⊓ coincide x z ≤ coincide y z :=
  below.mpr fun n => ((restrictAgree h inf_le_left) n).symm.trans
    ((below.mp (show p ⊓ coincide x z ≤ coincide x z from inf_le_right)) n)

variable (f : Color κ → RealName B)

def earlier (x : RealName B) (i : Color κ) : B :=
  ⨆ j : Set.Iio i, coincide x (f j.val)

def first (x : RealName B) (i : Color κ) : B :=
  coincide x (f i) ⊓ (earlier f x i)ᶜ

theorem firstTotal (hf : Function.Surjective f) (x : RealName B) :
    (⨆ i, first f x i) = ⊤ := by
  have h (i : Color κ) : coincide x (f i) ≤ ⨆ j, first f x j := by
    refine wellFounded_lt.induction (C := fun k => coincide x (f k) ≤ ⨆ j, first f x j) i ?_
    intro k ih
    have he : earlier f x k ≤ ⨆ j, first f x j := iSup_le fun j => ih j.val j.property
    calc
      _ = (coincide x (f k) ⊓ earlier f x k) ⊔ first f x k := sup_inf_inf_compl.symm
      _ ≤ _ := sup_le (inf_le_right.trans he) (le_iSup _ k)
  obtain ⟨i,hi⟩ := hf x
  refine top_unique (le_trans ?_ (h i))
  rw [hi]
  exact below.mpr fun _ => rfl

theorem firstDisjoint (x : RealName B) {i j : Color κ} (h : i < j) :
    Disjoint (first f x i) (first f x j) := by
  have e : coincide x (f i) ≤ earlier f x j :=
    le_iSup (fun k : Set.Iio j => coincide x (f k.val)) ⟨i,h⟩
  exact disjoint_compl_right.mono (inf_le_left.trans e) inf_le_right

def code (hf : Function.Surjective f) (x : RealName B) : Index B (Color κ) where
  piece := first f x
  total := firstTotal f hf x
  apart := by
    intro i j h
    rcases lt_or_gt_of_ne h with e|e
    · exact firstDisjoint f x e
    · exact (firstDisjoint f x e).symm

theorem firstMono {p : B} {x y : RealName B} (h : Agree p x y) (i : Color κ) :
    p ⊓ first f x i ≤ first f y i := by
  refine le_inf ((inf_le_inf_left _ inf_le_left).trans (changeLeft h _)) ?_
  refine le_compl_iff_disjoint_right.mpr (disjoint_iSup_iff.mpr fun j => ?_)
  apply disjoint_iff_inf_le.mpr
  have e := changeLeft (p := p) (x := y) (y := x) (fun n => (h n).symm) (f j.val)
  have he : coincide x (f j.val) ≤ earlier f x i :=
    le_iSup (fun k : Set.Iio i => coincide x (f k.val)) j
  exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
    (((inf_le_inf_right _ inf_le_left).trans e).trans he)).trans_eq compl_inf_eq_bot

theorem codeExact (hf : Function.Surjective f) (p : B) (x y : RealName B) :
    Agree p x y ↔ ∀ i, p ⊓ (code f hf x).piece i = p ⊓ (code f hf y).piece i := by
  constructor
  · intro h i
    exact le_antisymm (le_inf inf_le_left (firstMono f h i))
      (le_inf inf_le_left (firstMono f (x := y) (y := x) (p := p) (fun n => (h n).symm) i))
  · intro h
    apply below.mp
    calc
      p = ⨆ i, p ⊓ (code f hf x).piece i := by
        rw [← inf_iSup_eq, Index.total, inf_top_eq]
      _ ≤ _ := by
        refine iSup_le fun i => below.mpr ?_
        have hx : p ⊓ (code f hf x).piece i ≤ coincide x (f i) :=
          inf_le_right.trans inf_le_left
        have hy : p ⊓ (code f hf x).piece i ≤ coincide y (f i) := by
          rw [h i]
          exact inf_le_right.trans inf_le_left
        exact fun n => ((below.mp hx) n).trans ((below.mp hy) n).symm

end RealCount

theorem upperOfSize (hp : κ ^ ℵ₀ = κ) (h : #B ≤ κ) : Upper B κ := by
  have hs : #(RealName B) ≤ #(Color κ) :=
    (realNameBound hp h).trans_eq (mk_ord_toType κ).symm
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hs
  have hf := Function.LeftInverse.surjective (Function.leftInverse_invFun e.injective)
  exact ⟨_, RealCount.codeExact _ hf⟩

theorem upper [Nontrivial B] (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ)
    (hd : DensityLE B κ) (hc : CCC B) : Upper B κ :=
  upperOfSize hp ((((exactTransfer κ hκ).1 B).2.2 hd).2 hc hp).size

end IU1633
end

#print axioms IU1633.RealCount.codeExact
#print axioms IU1633.upperOfSize
#print axioms IU1633.upper
