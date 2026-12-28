module

public import Carve

/-!
Simultaneous avoidance of well-separated missed tuples. The choices
are made on a finite set of centres. Equality to a boundary fixes one
radius exactly. At separated sites all these keys are different.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

theorem atMostFunctions {I X : Type*} [Finite I] {b : ℕ} (f : I → Set X)
    (h : ∀ i, AtMost (f i) b) :
    AtMost {g : I → X | ∀ i, g i ∈ f i} (b ^ Nat.card I) := by
  let := Fintype.ofFinite I
  have fin : ∀ i, Finite (f i) := fun i => (h i).1.to_subtype
  let α := {g : I → X // ∀ i, g i ∈ f i}
  let w : α → ∀ i, f i := fun g i => ⟨g.val i,g.property i⟩
  have inj : Function.Injective w := fun _ _ e =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  refine ⟨Finite.pi' (fun i => (h i).1),?_⟩
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective w inj).trans ?_
  rw [Nat.card_pi,Nat.card_eq_fintype_card (α := I),← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => by rw [Nat.card_coe_set_eq]; exact (h i).2)

variable {d q L k M : ℕ} {P C : Set (Vec d)} {v : Fin k → Vec d}

def AllMiss (v : Fin k → Vec d) (q L : ℕ) (C : Set (Vec d)) :=
  {f : Rolls q L C | ∀ i, v i ∈ missed f}

def options (v : Fin k → Vec d) (q L : ℕ) (C : Set (Vec d)) :=
  {g : Fin k × Fin q → C | ∀ i, g i ∈ nearby L C (v i.1)}

def boundaryFamily (v : Fin k → Vec d) (q L : ℕ) (C : Set (Vec d))
    (g : Fin k × Fin q → C) := {f : Rolls q L C |
    ∀ i : Fin k × Fin q, dist (v i.1) (origin L (g i).val) = L + (f (i.2,g i)).val}

theorem allMiss_sub :
    AllMiss v q L C ⊆ ⋃ g ∈ options v q L C, boundaryFamily v q L C g := by
  intro f h
  choose g u using fun i : Fin k × Fin q => (show v i.1 ∈ missed f from h i.1) i.2
  refine mem_iUnion₂.mpr ⟨g,?_,u⟩
  intro i
  change dist (v i.1) (origin L (g i).val) ≤ 2*L
  rw [u]
  omega

theorem options_inj (h : Wide L v) {g : Fin k × Fin q → C} (p : g ∈ options v q L C) :
    Function.Injective (fun i => (i.2,g i)) := by
  intro i j e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  apply Prod.ext _ a
  by_contra n
  have hi : dist (v i.1) (origin L (g i).val) ≤ 2*L := p i
  have hj : dist (v j.1) (origin L (g j).val) ≤ 2*L := p j
  rw [b] at hi
  have t := dist_tri (v i.1) (origin L (g j).val) (v j.1)
  rw [dist_symm (origin _ _) (v j.1)] at t
  have := h _ _ n
  omega

variable [Finite C]

theorem optionCount (h : Wide L v) {g : Fin k × Fin q → C} (p : g ∈ options v q L C) :
    L^(k*q) * (boundaryFamily v q L C g).ncard ≤ (univ : Set (Rolls q L C)).ncard := by
  have u := Ordered.resample (fun i => (i.2,g i)) (options_inj h p)
    univ (boundaryFamily v q L C g) (fun _ => ()) (fun _ _ _ => mem_univ _)
    (by
      intro f a t b _ i
      exact Fin.ext (Nat.add_left_cancel ((a i).symm.trans (b i))))
  simpa only [Nat.card_prod,Nat.card_fin,show Nat.card Unit = 1 by simp,one_mul,mul_one,Nat.mul_comm] using u

theorem allMiss_count (p : 0 < L) (h : Wide L v) :
    L^(k*q) * (AllMiss v q L C).ncard ≤
      (7^d)^(k*q) * (univ : Set (Rolls q L C)).ncard := by
  have b : AtMost (options v q L C) ((7^d)^(k*q)) := by
    simpa only [options,Nat.card_prod,Nat.card_fin] using
      (atMostFunctions (fun i : Fin k × Fin q => nearby L C (v i.1)) (fun i => nearCount p C _))
  refine (Nat.mul_le_mul_left _ (ncard_mono allMiss_sub)).trans ?_
  exact (Ordered.countUnion b.1 (fun _ _ => toFinite _) (fun _ e => optionCount h e)).trans
    (Nat.mul_le_mul_right _ b.2)

def tuples (L k : ℕ) (s : Vec d) (P : Set (Vec d)) :=
  {v : Fin k → Vec d | Wide L v ∧ ∀ i, v i ∈ P ∩ cube (5*k*L) s}

def trouble (L k q : ℕ) (C : Set (Vec d)) (s : Vec d) (P : Set (Vec d)) :=
  ⋃ v ∈ tuples L k s P, AllMiss v q L C

theorem trouble_count (p : 0 < L) (bound : Sparse (5*k*L) M P) (s : Vec d) :
    L^(k*q) * (trouble L k q C s P).ncard ≤
      M^k * ((7^d)^(k*q) * (univ : Set (Rolls q L C)).ncard) := by
  have t : AtMost (tuples L k s P) (M^k) := by
    have a := atMostFunctions (fun _ : Fin k => P ∩ cube (5*k*L) s) (fun _ => bound s)
    rw [Nat.card_fin] at a
    exact a.sub (fun _ h => h.2)
  exact (Ordered.countUnion t.1 (fun _ _ => toFinite _) (fun _ e => allMiss_count p e.1)).trans
    (Nat.mul_le_mul_right _ t.2)

omit [Finite C] in
theorem layerRoom {s h c : ℕ} (p : 2 ≤ s) (large : (5*(M+1))^h * (7^d)^(h+1) ≤ s)
    (e : L = s^(c+2)) :
    s^M * ((s^c*(5*(M+1)*L)^h)^(M+1) * (7^d)^((M+1)*(h+1))) < L^((M+1)*(h+1)) := by
  let k := M+1
  have a : s^M < s^k := pow_lt_pow_right₀ p (Nat.lt_succ_self _)
  have b : s*(s^c*(5*k*L)^h*(7^d)^(h+1)) ≤ L^(h+1) := by
    rw [mul_pow]
    calc
      _ = (L^h * s^c * s) * ((5*k)^h * (7^d)^(h+1)) := by ring
      _ ≤ (L^h * s^c * s) * s := Nat.mul_le_mul_left _ large
      _ = L^(h+1) := by
        rw [pow_succ L h]
        conv_rhs => rhs; rw [e,pow_add]
        ring
  have sl : 0 < L := by rw [e]; positivity
  rw [Nat.mul_comm (M+1) (h+1),pow_mul _ (h+1),pow_mul L (h+1),← mul_pow]
  exact (Nat.mul_lt_mul_of_pos_right a (by positivity)).trans_le
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left b _)

omit [Finite C] in
theorem layers {I : Type*} {s h c : ℕ} (p : 2 ≤ s) (large : (5*(M+1))^h * (7^d)^(h+1) ≤ s)
    (enough : 5*(M+1) ≤ s) (A : Set I) (size : AtMost A (s^M))
    (site : I → Vec d) (F : I → Set (Vec d))
    (cnt : ∀ i ∈ A, ∀ L, 1 ≤ L → Sparse L (s^c * L^h) (F i)) :
    ∃ W : Fin (h+1) → Set (Vec d),
      (∀ i ∈ A, ∀ j y, Chain (Near 1) (W j) (site i) y → Near (s*s^(c+2)) (site i) y) ∧
      ∀ i ∈ A, ∀ y, Chain (Near 1) {x | x ∈ F i ∧ ∀ j, x ∉ W j} (site i) y →
        Near (s*s^(c+2)) (site i) y := by
  let k := M+1
  let L := s^(c+2)
  let q := h+1
  let C := (fun i => block L (site i)) '' A
  have t : 0 < L := pow_pos (by omega) _
  have : Nonempty (Fin L) := ⟨⟨0,t⟩⟩
  have : Finite C := (size.1.image _).to_subtype
  let all := (univ : Set (Rolls q L C))
  let bad := ⋃ i ∈ A, trouble L k q C (site i) (F i)
  have u : L^(k*q) * bad.ncard ≤ A.ncard *
      ((s^c*(5*k*L)^h)^k * ((7^d)^(k*q) * all.ncard)) :=
    Ordered.countUnion size.1 (fun _ _ => toFinite _)
      (fun i e => trouble_count t (cnt i e _ (show 0 < 5*k*L by unfold k; positivity)) _)
  have proper : bad.ncard < all.ncard := by
    apply lt_of_mul_lt_mul_left' (a := L^(k*q))
    rw [← Nat.mul_assoc _ _ all.ncard,← Nat.mul_assoc _ _ all.ncard] at u
    have line := (Nat.mul_le_mul_right _ size.2).trans_lt (layerRoom p large (rfl : L = _))
    exact u.trans_lt (Nat.mul_lt_mul_of_pos_right line
      ((ncard_pos (toFinite all)).mpr univ_nonempty))
  obtain ⟨f,_,good⟩ := not_subset.mp
    (show ¬all ⊆ bad from fun sub => (not_lt_of_ge (ncard_mono sub)) proper)
  refine ⟨keep f,?_,?_⟩
  · intro i hi j y path
    exact (keepBound t f j (mem_image_of_mem _ hi) path).mono
      (Nat.mul_le_mul_right _ (by omega))
  intro i hi y path
  by_contra fail
  have big : 5*k*L ≤ dist (site i) y :=
    (Nat.mul_le_mul_right _ enough).trans (not_le.mp (mt dist_le.mp fail)).le
  obtain ⟨v,w,e⟩ := extract t path big
  apply good
  refine mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨v,?_,?_⟩⟩
  · exact ⟨w,fun j => ⟨(e j).1.1,(e j).2⟩⟩
  exact fun j => (miss_iff f _).mpr (e j).1.2

end Weiss.Box
