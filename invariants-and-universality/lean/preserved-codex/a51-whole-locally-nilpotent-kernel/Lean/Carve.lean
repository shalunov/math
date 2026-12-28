module

public import Counting

/-!
Lattice layers. A site belongs to a layer if it lies on none of the
integer boundaries at that layer. Every point is strictly inside a box
at its own coarse grid site. An adjacent path in the layer cannot cross
that boundary.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

inductive Chain {X : Type*} (E : X → X → Prop) (A : Set X) (x : X) : X → Prop
  | refl (p : x ∈ A) : Chain E A x x
  | tail {y z : X} (u : Chain E A x y) (e : E y z) (p : z ∈ A) : Chain E A x z

namespace Chain
variable {X Y : Type*} {E T : X → X → Prop} {R : Y → Y → Prop}
    {A B : Set X} {D : Set Y} {x y z : X}

theorem left (p : Chain E A x y) : x ∈ A := by
  induction p with
  | refl h => exact h
  | tail _ _ _ h => exact h

theorem right (p : Chain E A x y) : y ∈ A := by
  cases p with
  | refl h => exact h
  | tail _ _ h => exact h

theorem trans (p : Chain E A x y) (q : Chain E A y z) : Chain E A x z := by
  induction q with
  | refl => exact p
  | tail _ e h ih => exact ih.tail e h

theorem symm (p : Chain E A x y) (s : ∀ {x y}, E x y → E y x) : Chain E A y x := by
  induction p with
  | refl h => exact .refl h
  | tail u e h ih => exact ((Chain.refl h).tail (s e) u.right).trans ih

theorem map (p : Chain E A x y) (f : X → Y) (a : ∀ x ∈ A, f x ∈ D)
    (t : ∀ x ∈ A, ∀ y ∈ A, E x y → R (f x) (f y)) : Chain R D (f x) (f y) := by
  induction p with
  | refl h => exact .refl (a _ h)
  | tail u e h ih => exact ih.tail (t _ u.right _ h e) (a _ h)

theorem mono (p : Chain E A x y) (a : A ⊆ B)
    (t : ∀ x ∈ A, ∀ y ∈ A, E x y → T x y) : Chain T B x y :=
  p.map id (fun _ h => a h) t

theorem restrict (p : Chain E A x y) (a : ∀ z, Chain E A x z → z ∈ B) : Chain E B x y := by
  induction p with
  | refl h => exact .refl (a _ (.refl h))
  | tail u e h ih => exact ih.tail e (a _ (u.tail e h))

end Chain

variable {d k a b q L : ℕ} {x y z : Vec d} {P C F : Set (Vec d)}

def dist (x y : Vec d) := Finset.univ.sup fun i => (x i-y i).natAbs

theorem dist_le : dist x y ≤ a ↔ Near a x y := by
  simp only [dist,Finset.sup_le_iff,Finset.mem_univ,true_implies,Near]

theorem nearDist (x y : Vec d) : Near (dist x y) x y := dist_le.mp le_rfl

theorem dist_tri (x y z : Vec d) : dist x z ≤ dist x y + dist y z :=
  dist_le.mpr ((nearDist x y).trans (nearDist y z))

theorem dist_symm (x y : Vec d) : dist x y = dist y x :=
  le_antisymm (dist_le.mpr (nearDist _ _).symm) (dist_le.mpr (nearDist _ _).symm)

theorem dist_self (x : Vec d) : dist x x = 0 := Nat.eq_zero_of_le_zero
  (dist_le.mpr (.refl _ _))

theorem hit (p : Chain (Near 1) P x y) (h : a ≤ dist x y) :
    ∃ z ∈ P, dist x z = a := by
  induction p with
  | refl v =>
    rw [dist_self] at h
    exact ⟨_,v,(dist_self _).trans (Nat.eq_zero_of_le_zero h).symm⟩
  | @tail y z _ e v ih =>
    by_cases u : a ≤ dist x y
    · exact ih u
    have := dist_tri x y z
    have := dist_le.mpr e
    exact ⟨_,v,by omega⟩

def origin (L : ℕ) (c : Vec d) : Vec d := fun i => c i * L

theorem inside (p : 0 < L) (x : Vec d) : dist x (origin L (block L x)) < L := by
  suffices dist x (origin L (block L x)) ≤ L-1 by omega
  apply dist_le.mpr
  intro i
  have h : (0:ℤ) < L := by exact_mod_cast p
  have e := Int.ediv_mul_add_emod (x i) L
  have l := Int.emod_nonneg (x i) h.ne'
  have u := Int.emod_lt_of_pos (x i) h
  simp only [origin,block,site]
  omega

def nearby (L : ℕ) (C : Set (Vec d)) (x : Vec d) :=
  {c : C | dist x (origin L c.val) ≤ 2*L}

theorem nearCount (p : 0 < L) (C : Set (Vec d)) (x : Vec d) :
    AtMost (nearby L C x) (7^d) := by
  have sub : MapsTo Subtype.val (nearby L C x) (cube 3 (block L x)) := by
    intro c hc i
    have h : Near (2*L) x (origin L c.val) := dist_le.mp hc
    have v := (h.symm.trans (dist_le.mp (inside p x).le)) i
    simp only [origin,block,site,← _root_.sub_mul] at v
    rw [Int.natAbs_mul,Int.natAbs_natCast] at v
    simp only [block,site]
    exact Nat.le_of_mul_le_mul_right (by omega) p
  have a := cube_bound 3 (block L x)
  exact ⟨Finite.of_injOn sub Subtype.val_injective.injOn a.1,
    (ncard_le_ncard_of_injOn _ sub Subtype.val_injective.injOn a.1).trans a.2⟩

abbrev Rolls (q L : ℕ) (C : Set (Vec d)) := (Fin q × C) → Fin L

def keep (f : Rolls q L C) (i : Fin q) :=
  {x : Vec d | ∀ c : C, dist x (origin L c.val) ≠ L + (f (i,c)).val}

def missed (f : Rolls q L C) :=
  {x : Vec d | ∀ i : Fin q, ∃ c : C, dist x (origin L c.val) = L + (f (i,c)).val}

theorem miss_iff (f : Rolls q L C) (x : Vec d) :
    x ∈ missed f ↔ ∀ i, x ∉ keep f i := by simp [missed,keep]

theorem keepBound (p : 0 < L) (f : Rolls q L C) (i : Fin q) (mem : block L x ∈ C)
    (path : Chain (Near 1) (keep f i) x y) : Near (4*L) x y := by
  let c : C := ⟨block L x,mem⟩
  let z := origin L c.val
  have b : dist x z < L := inside p x
  have hi : dist y z < L + (f (i,c)).val := by
    induction path with
    | refl => omega
    | @tail y w _ e v ih =>
      have l := dist_tri w y z
      have a := dist_le.mpr e.symm
      have h : dist w z ≠ L + (f (i,c)).val := v c
      omega
  have l := dist_tri x z y
  rw [dist_symm z y] at l
  exact dist_le.mp (by omega)

def Wide (L : ℕ) (v : Fin k → Vec d) :=
  ∀ i j, i ≠ j → 4*L < dist (v i) (v j)

theorem extract (p : 0 < L) (path : Chain (Near 1) P x y) (big : 5*k*L ≤ dist x y) :
    ∃ v : Fin k → Vec d, Wide L v ∧ ∀ i, v i ∈ P ∩ cube (5*k*L) x := by
  have h (i : Fin k) : 5*i.val*L ≤ 5*k*L :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ i.isLt.le)
  choose v hv e using fun i => hit path ((h i).trans big)
  have le (i j : Fin k) (l : i < j) : 4*L < dist (v i) (v j) := by
    have t := dist_tri x (v i) (v j)
    rw [e,e] at t
    have u := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 5 (show i.val+1 ≤ j.val from l))
    rw [Nat.mul_succ,Nat.add_mul] at u
    omega
  refine ⟨v,?_,fun i => ⟨hv i,dist_le.mp (by rw [dist_symm,e]; exact h i)⟩⟩
  intro i j n
  rcases lt_or_gt_of_ne n with a|a
  · exact le i j a
  rw [dist_symm]
  exact le j i a

end Weiss.Box
