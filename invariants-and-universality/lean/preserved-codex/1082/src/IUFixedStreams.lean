import IUFixedBounded
import IUFixedPool
import IUFinite
import IUOrdinal

/-!
# Restricted stream transformations by bounded separation

All quantification over streams is over the model's own subsets of ω.
The graphs have the public `Square.restricted` representation, including
the prescribed default for the first occurrence search.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
open InvariantsUniversality.JPCube (Cantor)
open Square
open scoped Classical

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies
local infix:20 " ⟺ₘ " => equiv

namespace StreamOps

variable {W : ZFSet.{0}} (B : BoundedOps W)

include B in
theorem nat_mem (n : ℕ) : nat n ∈ W := B.transitive.mem_trans (nat_omega n) B.infinity

theorem real_sub (x : Cantor) : real x ⊆ ZFSet.omega := by
  intro z hz
  obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
  exact nat_omega i.val

theorem real_of_sub {z : ZFSet.{0}} (hz : z ⊆ ZFSet.omega) : ∃ x, real x = z := by
  let x : Cantor := fun i => decide (nat i ∈ z)
  refine ⟨x, ZFSet.ext fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hy
    exact of_decide_eq_true i.property
  · intro hy
    obtain ⟨n, rfl⟩ := Pool.omega_cases (hz hy)
    exact (mem_real x n).mpr (decide_eq_true hy)

include B in
theorem reals_mem : reals W ∈ W := by
  obtain ⟨Y, hY, h⟩ := B.power _ B.infinity
  suffices Y = reals W by rwa [← this]
  refine ZFSet.ext fun z => ?_
  constructor
  · intro hz
    have hzW := B.transitive.mem_trans hz hY
    obtain ⟨x, rfl⟩ := real_of_sub ((h _ hzW).mp hz)
    exact mem_reals (⟨x, hzW⟩ : X W)
  · intro hz
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hz
    exact (h _ x.property).mpr (real_sub x.val)

/-- The parameters in the matrix of `rel` have indices 5 onward.
Indices 1 and 0 hold the two components of the ordered pair. -/
def arg (i : ℕ) : Tm := fun n => .var (n + i)

include B in
theorem rel {C D : ZFSet.{0}} (hC : C ∈ W) (hD : D ∈ W)
    (v : List ZFSet.{0}) (hv : ∀ y ∈ v, y ∈ W)
    (φ : Formula) (hb : isBounded φ) (R : ZFSet.{0} → ZFSet.{0} → Prop)
    (he : ∀ x y z, φ.eval W (y :: x :: z :: C :: D :: v) ↔ R x y) :
    pairSep R C D ∈ W := by
  let ψ := Formula.bex (.var 1) (.bex (.var 3)
    (.conj (.eq (.var 2) (.pair (.var 1) (.var 0))) φ))
  have hv' : ∀ y ∈ C :: D :: v, y ∈ W := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hC
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hD
    exact hv y hy
  have h := B.transfer ψ (by simp [ψ, isBounded, hb]) (C :: D :: v) hv'
    (B.prod hC hD) (fun z => ∃ x ∈ C, ∃ y ∈ D, z = pair x y ∧ R x y)
    (fun z _ => by
      change (∃ x ∈ C, ∃ y ∈ D, z = pair x y ∧ φ.eval W (y :: x :: z :: C :: D :: v)) ↔ _
      simp only [he])
  convert h using 1
  refine ZFSet.ext fun z => ?_
  rw [mem_pairSep, mem_sep]
  exact ⟨fun h' => ⟨by
      obtain ⟨x, hx, y, hy, he', _⟩ := h'
      exact mem_prod.mpr ⟨x, hx, y, hy, he'⟩, h'⟩, And.right⟩

theorem mem_rel {C D x y : ZFSet.{0}} {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (hx : x ∈ C) (hy : y ∈ D) : pair x y ∈ pairSep R C D ↔ R x y := by
  rw [mem_pairSep]
  constructor
  · rintro ⟨a, _, b, _, he, h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.mp he
    exact h
  · exact fun h => ⟨x, hx, y, hy, rfl, h⟩

theorem restricted_iff {f : Cantor → Cantor} (x y : X W) :
    pair (real x.val) (real y.val) ∈ restricted W f ↔ y.val = f x.val := by
  rw [restricted, ZFSet.mem_range]
  constructor
  · rintro ⟨z, he⟩
    obtain ⟨hx, hy⟩ := pair_inj.mp he
    rw [← real_injective hx]
    exact (real_injective hy).symm
  · exact fun h => ⟨x, congrArg (fun z => pair (real x.val) (real z)) h.symm⟩

theorem from_rel {f : Cantor → Cantor} (hf : ∀ x : X W, real (f x.val) ∈ W)
    {R : ZFSet.{0} → ZFSet.{0} → Prop} (h : pairSep R (reals W) (reals W) ∈ W)
    (he : ∀ x y : X W, R (real x.val) (real y.val) ↔ y.val = f x.val) :
    Internal W f := by
  refine ⟨hf, ?_⟩
  suffices pairSep R (reals W) (reals W) = restricted W f by rwa [← this]
  apply ZFSet.ext
  intro z
  rw [mem_pairSep]
  constructor
  · rintro ⟨u, hu, v, hv, rfl, hr⟩
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hu
    obtain ⟨y, rfl⟩ := ZFSet.mem_range.mp hv
    exact (restricted_iff x y).mpr ((he x y).mp hr)
  · intro hz
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hz
    let y : X W := ⟨f x.val, hf x⟩
    exact ⟨_, mem_reals x, _, mem_reals y, rfl, (he x y).mpr rfl⟩

include B in
theorem from_bits {f : Cantor → Cantor} {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (h : pairSep R (reals W) ZFSet.omega ∈ W)
    (he : ∀ (x : X W) (i : ℕ), R (real x.val) (nat i) ↔ f x.val i = true) :
    Internal W f := by
  let F := pairSep R (reals W) ZFSet.omega
  have bit (x : X W) (i : ℕ) : pair (real x.val) (nat i) ∈ F ↔ f x.val i = true :=
    (mem_rel (mem_reals x) (nat_omega i)).trans (he x i)
  have hf (x : X W) : real (f x.val) ∈ W := by
    have ht := B.transfer (.mem (.pair (.var 1) (.var 0)) (.var 2)) (by decide)
      [real x.val, F] (by simp [x.property, F, h]) B.infinity
      (fun i => pair (real x.val) i ∈ F) (fun _ _ => Iff.rfl)
    suffices (ZFSet.sep (fun i => pair (real x.val) i ∈ F) ZFSet.omega) =
        real (f x.val) by rwa [← this]
    refine ZFSet.ext fun z => ?_
    rw [mem_sep]
    constructor
    · rintro ⟨hz, hv⟩
      obtain ⟨i, rfl⟩ := Pool.omega_cases hz
      exact (mem_real _ _).mpr ((bit x i).mp hv)
    · intro hz
      have hw := real_sub _ hz
      obtain ⟨i, rfl⟩ := Pool.omega_cases hw
      exact ⟨hw, (bit x i).mpr ((mem_real _ _).mp hz)⟩
  have hg := rel B (reals_mem B) (reals_mem B) [ZFSet.omega, F] (by simp [B.infinity, F, h])
    ((Ab (arg 5) fun i => i ∊ₘ arg 0 ⟺ₘ pack (arg 1) i ∊ₘ arg 6) 0) (by decide)
    (fun x y => ∀ i ∈ ZFSet.omega, i ∈ y ↔ pair x i ∈ F) (fun _ _ _ => Iff.rfl)
  apply from_rel hf hg
  intro x y
  constructor
  · intro hy
    funext i
    exact Bool.eq_iff_iff.mpr ((mem_real y.val i).symm.trans
      ((hy _ (nat_omega i)).trans (bit x i)))
  · intro hy i hi
    obtain ⟨n, rfl⟩ := Pool.omega_cases hi
    rw [mem_real, bit, hy]

end StreamOps

open StreamOps

variable {W : ZFSet.{0}} (B : BoundedOps W)
include B

theorem zeros_of_bounded : Internal W (fun _ _ => false) := by
  have h := rel B (reals_mem B) B.infinity [] (by simp)
    (.neg (.eq (.var 0) (.var 0))) (by decide) (fun _ y => y ≠ y) (fun _ _ _ => Iff.rfl)
  exact from_bits B h (fun _ _ => by simp)

theorem prepend_of_bounded :
    ∀ b : Bool, Internal W (fun x n => if n = 0 then b else x (n-1)) := by
  intro b
  have h := rel B (reals_mem B) B.infinity [nat 0, nat b.toNat, nat 1, ZFSet.omega]
    (by simp [nat_mem B, B.infinity])
    (((arg 0 ≐ₘ arg 5 ∧ₘ arg 6 ≐ₘ arg 7) ∨ₘ
       Eb (arg 8) fun i => Pool.succF i (arg 0) ∧ₘ i ∊ₘ arg 1) 0)
    (by decide)
    (fun x y => (y = nat 0 ∧ nat b.toNat = nat 1) ∨
      ∃ i ∈ ZFSet.omega, Pool.Succ i y ∧ i ∈ x) (fun _ _ _ => Iff.rfl)
  apply from_bits B h
  intro x n
  have hr : (∃ i ∈ ZFSet.omega, Pool.Succ i (nat n) ∧ i ∈ real x.val) ↔
      ∃ i : ℕ, i + 1 = n ∧ x.val i = true := by
    constructor
    · rintro ⟨i, hi, hs, he⟩
      obtain ⟨k, rfl⟩ := Pool.omega_cases hi
      exact ⟨k, (Pool.succ_iff _ _).mp hs, (mem_real _ _).mp he⟩
    · rintro ⟨k, hs, he⟩
      exact ⟨_, nat_omega k, (Pool.succ_iff _ _).mpr hs, (mem_real _ _).mpr he⟩
  rw [hr, nat_injective.eq_iff, nat_injective.eq_iff]
  cases n <;> cases b <;> simp

theorem comp_of_bounded :
    ∀ {f g}, Internal W f → Internal W g → Internal W (f ∘ g) := by
  intro f g hf hg
  have ht := rel B (reals_mem B) (reals_mem B)
    [reals W, restricted W g, restricted W f] (by simp [reals_mem B, hg.2, hf.2])
    ((Eb (arg 5) fun z => pack (arg 1) z ∊ₘ arg 6 ∧ₘ pack z (arg 0) ∊ₘ arg 7) 0)
    (by decide)
    (fun x y => ∃ z ∈ reals W, pair x z ∈ restricted W g ∧ pair z y ∈ restricted W f)
    (fun _ _ _ => Iff.rfl)
  refine from_rel (fun x => hf.1 ⟨g x.val, hg.1 x⟩) ht ?_
  intro x y
  constructor
  · rintro ⟨z, hz, hx, hy⟩
    obtain ⟨u, rfl⟩ := ZFSet.mem_range.mp hz
    rw [restricted_iff x u] at hx
    rw [restricted_iff u y] at hy
    exact hy.trans (congrArg f hx)
  · intro he
    let u : X W := ⟨g x.val, hg.1 x⟩
    exact ⟨_, mem_reals u, (restricted_iff x u).mpr rfl, (restricted_iff u y).mpr he⟩

namespace StreamOps

omit B

def eitherGraph (F G : ZFSet.{0}) (p : ZFSet.{0} → Prop) (x y : ZFSet.{0}) : Prop :=
  (p x ∧ pair x y ∈ F) ∨ (¬ p x ∧ pair x y ∈ G)

def eitherF (F G : Tm) (p : Fm) : Fm :=
  (p ∧ₘ pack (arg 1) (arg 0) ∊ₘ F) ∨ₘ (negation p ∧ₘ pack (arg 1) (arg 0) ∊ₘ G)

theorem conditional {f g : Cantor → Cantor} (hf : Internal W f) (hg : Internal W g)
    (P : Cantor → Prop) [DecidablePred P] {p : ZFSet.{0} → Prop}
    (he : ∀ x : Cantor, p (real x) ↔ P x)
    (ht : pairSep (eitherGraph (restricted W f) (restricted W g) p) (reals W) (reals W) ∈ W) :
    Internal W (fun x => if P x then f x else g x) := by
  refine from_rel ?_ ht ?_
  · intro x
    split
    · exact hf.1 x
    · exact hg.1 x
  · intro x y
    rw [eitherGraph, he, restricted_iff x y, restricted_iff x y]
    by_cases h : P x.val <;> simp [h]

def Addition (T : ZFSet.{0}) : Prop :=
  ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ T ↔ i + j = k

def hitF (w T j b o x i : Tm) : Fm :=
  Eb w fun s => Pool.cell T i j s ∧ₘ (s ∊ₘ x ⟺ₘ b ≐ₘ o)

def Hit (T : ZFSet.{0}) (j : ℕ) (b : Bool) (x i : ZFSet.{0}) : Prop :=
  ∃ s ∈ ZFSet.omega, pair (pair i (nat j)) s ∈ T ∧ (s ∈ x ↔ nat b.toNat = nat 1)

def anyHit (T : ZFSet.{0}) (j : ℕ) (b : Bool) (x : ZFSet.{0}) : Prop :=
  ∃ i ∈ ZFSet.omega, Hit T j b x i

variable {T : ZFSet.{0}}

theorem hit_iff (ht : Addition T) (j : ℕ) (b : Bool) (x : Cantor) (i : ℕ) :
    Hit T j b (real x) (nat i) ↔ x (i+j) = b := by
  have hb : (nat (i+j) ∈ real x ↔ nat b.toNat = nat 1) ↔ x (i+j) = b := by
    rw [mem_real, nat_injective.eq_iff]
    cases x (i+j) <;> cases b <;> simp
  constructor
  · rintro ⟨s, hs, he, hv⟩
    obtain ⟨k, rfl⟩ := Pool.omega_cases hs
    obtain rfl := (ht i j k).mp he
    exact hb.mp hv
  · exact fun h => ⟨_, nat_omega (i+j), (ht _ _ _).mpr rfl, hb.mpr h⟩

theorem anyHit_iff (ht : Addition T) (j : ℕ) (b : Bool) (x : Cantor) :
    anyHit T j b (real x) ↔ ∃ i, x (i+j) = b := by
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨n, rfl⟩ := Pool.omega_cases hi
    exact ⟨n, (hit_iff ht j b x n).mp he⟩
  · exact fun ⟨i, hi⟩ => ⟨_, nat_omega i, (hit_iff ht j b x i).mpr hi⟩

def firstF (w T j b o z x i : Tm) : Fm :=
  (hitF w T j b o x i ∧ₘ Ab w fun u => u ∊ₘ i ⟹ₘ negation (hitF w T j b o x u)) ∨ₘ
  (i ≐ₘ z ∧ₘ negation (Eb w fun u => hitF w T j b o x u))

def First (T : ZFSet.{0}) (j : ℕ) (b : Bool) (x i : ZFSet.{0}) : Prop :=
  (Hit T j b x i ∧ ∀ u ∈ ZFSet.omega, u ∈ i → ¬ Hit T j b x u) ∨
  (i = nat 0 ∧ ¬ anyHit T j b x)

def firstIndex (j : ℕ) (b : Bool) (x : Cantor) : ℕ :=
  if h : ∃ i, x (i+j) = b then Nat.find h else 0

theorem first_iff (ht : Addition T) (j : ℕ) (b : Bool) (x : Cantor) (i : ℕ) :
    First T j b (real x) (nat i) ↔ firstIndex j b x = i := by
  have lt (n : ℕ) : nat n ∈ nat i ↔ n < i := by
    rw [nat, nat, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]
  have neg : (∀ u ∈ ZFSet.omega, u ∈ nat i → ¬ Hit T j b (real x) u) ↔
      ∀ n < i, x (n+j) ≠ b := by
    constructor
    · exact fun h n hn he => h _ (nat_omega n) ((lt n).mpr hn) ((hit_iff ht _ _ _ _).mpr he)
    · intro h u hu hi he
      obtain ⟨n, rfl⟩ := Pool.omega_cases hu
      exact h n ((lt n).mp hi) ((hit_iff ht _ _ _ _).mp he)
  rw [First, neg, hit_iff ht, anyHit_iff ht, nat_injective.eq_iff, firstIndex]
  split
  next h => simp [h, Nat.find_eq_iff]
  next h =>
    have hno : x (i+j) ≠ b := fun hi => h ⟨i, hi⟩
    rw [or_iff_right (fun H => hno H.1), and_iff_left h, eq_comm]

def droppedF (w T j k b o z x n : Tm) : Fm :=
  Eb w fun i => firstF w T j b o z x i ∧ₘ
  Eb w fun u => Eb w fun v => Pool.cell T i k u ∧ₘ Pool.cell T u n v ∧ₘ v ∊ₘ x

def Dropped (T : ZFSet.{0}) (j k : ℕ) (b : Bool) (x n : ZFSet.{0}) : Prop :=
  ∃ i ∈ ZFSet.omega, First T j b x i ∧
    ∃ u ∈ ZFSet.omega, ∃ v ∈ ZFSet.omega,
      pair (pair i (nat k)) u ∈ T ∧ pair (pair u n) v ∈ T ∧ v ∈ x

theorem drop_iff (ht : Addition T) (j k : ℕ) (b : Bool) (x : Cantor) (n : ℕ) :
    Dropped T j k b (real x) (nat n) ↔ x (firstIndex j b x + k + n) = true := by
  constructor
  · rintro ⟨i, hi, hi', u, hu, v, hv, e1, e2, hem⟩
    obtain ⟨a, rfl⟩ := Pool.omega_cases hi
    obtain ⟨s, rfl⟩ := Pool.omega_cases hu
    obtain ⟨t, rfl⟩ := Pool.omega_cases hv
    obtain rfl := (ht a k s).mp e1
    obtain rfl := (ht _ n t).mp e2
    rw [(first_iff ht j b x a).mp hi']
    exact (mem_real _ _).mp hem
  · intro h
    let a := firstIndex j b x
    exact ⟨_, nat_omega a, (first_iff ht j b x a).mpr rfl,
      _, nat_omega (a+k), _, nat_omega (a+k+n),
      (ht _ _ _).mpr rfl, (ht _ _ _).mpr rfl, (mem_real _ _).mpr h⟩

end StreamOps

theorem test_of_bounded :
    ∀ (j : ℕ) {f g}, Internal W f → Internal W g →
      Internal W (fun x => if x j then f x else g x) := by
  intro j f g hf hg
  have ht := rel B (reals_mem B) (reals_mem B)
    [restricted W f, restricted W g, nat j] (by simp [hf.2, hg.2, nat_mem B])
    (eitherF (arg 5) (arg 6) (arg 7 ∊ₘ arg 1) 0) (by decide)
    (eitherGraph (restricted W f) (restricted W g) (fun x => nat j ∈ x))
    (fun _ _ _ => Iff.rfl)
  exact conditional hf hg (fun x => x j = true) (fun x => mem_real x j) ht

variable (ha : ∃ T ∈ W, ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ T ↔ i + j = k)

include ha in
theorem branch_of_bounded :
    ∀ (j : ℕ) (b : Bool) {f g}, Internal W f → Internal W g →
      Internal W (fun x => if ∃ k, x (k+j) = b then f x else g x) := by
  intro j b f g hf hg
  obtain ⟨T, hT, et⟩ := ha
  have ht := rel B (reals_mem B) (reals_mem B)
    [restricted W f, restricted W g, ZFSet.omega, T, nat j, nat b.toNat, nat 1]
    (by simp [hf.2, hg.2, B.infinity, hT, nat_mem B])
    (eitherF (arg 5) (arg 6) (Eb (arg 7) fun i =>
      hitF (arg 7) (arg 8) (arg 9) (arg 10) (arg 11) (arg 1) i) 0) (by decide)
    (eitherGraph (restricted W f) (restricted W g) (anyHit T j b))
    (fun _ _ _ => Iff.rfl)
  exact conditional hf hg (fun x => ∃ k, x (k+j) = b) (anyHit_iff et j b) ht

include ha in
theorem drop_of_bounded :
    ∀ (j k : ℕ) (b : Bool), Internal W (fun x n =>
      x ((if h : ∃ i, x (i+j) = b then Nat.find h else 0) + k + n)) := by
  intro j k b
  obtain ⟨T, hT, et⟩ := ha
  have ht := rel B (reals_mem B) B.infinity
    [ZFSet.omega, T, nat j, nat k, nat b.toNat, nat 1, nat 0]
    (by simp [B.infinity, hT, nat_mem B])
    (droppedF (arg 5) (arg 6) (arg 7) (arg 8) (arg 9) (arg 10) (arg 11) (arg 1) (arg 0) 0)
    (by decide) (Dropped T j k b) (fun _ _ _ => Iff.rfl)
  exact from_bits B ht (fun x n => drop_iff et j k b x.val n)

namespace StreamOps

/-- A certificate lives in the internal power set of ω × D. The equations
only involve entries of the proposed certificate and the relation itself. -/
def walkF (K D R x w z i y : Tm) : Fm :=
  Eb K fun H => pack i y ∊ₘ H ∧ₘ
    Ab w fun j => Ab D fun v => pack j v ∊ₘ H ⟹ₘ
      (j ≐ₘ z ∧ₘ v ≐ₘ x) ∨ₘ
      Eb w fun k => Eb D fun u =>
        Pool.succF k j ∧ₘ pack k u ∊ₘ H ∧ₘ pack u v ∊ₘ R

def Walk (K D R x i y : ZFSet.{0}) : Prop :=
  ∃ H ∈ K, pair i y ∈ H ∧
    ∀ j ∈ ZFSet.omega, ∀ v ∈ D, pair j v ∈ H →
      (j = nat 0 ∧ v = x) ∨
      ∃ k ∈ ZFSet.omega, ∃ u ∈ D, Pool.Succ k j ∧ pair k u ∈ H ∧ pair u v ∈ R

theorem walk_iff {K D R : ZFSet.{0}} (hD : D ∈ W) (hK : K ∈ W)
    (hpow : ∀ z ∈ W, z ∈ K ↔ z ⊆ prod ZFSet.omega D)
    (single : ∀ x y z, pair x y ∈ R → pair x z ∈ R → y = z)
    (u : ℕ → ZFSet.{0}) (hu : ∀ n, u n ∈ D) (hs : ∀ n, pair (u n) (u (n+1)) ∈ R)
    (n : ℕ) {y : ZFSet.{0}} (hy : y ∈ D) :
    Walk K D R (u 0) (nat n) y ↔ u n = y := by
  induction n generalizing y with
  | zero =>
    constructor
    · rintro ⟨H, _, he, spec⟩
      rcases spec _ (nat_omega 0) _ hy he with ⟨_, e⟩ | ⟨k, hk, _, _, s, _⟩
      · exact e.symm
      · obtain ⟨i, rfl⟩ := Pool.omega_cases hk
        exact (Nat.succ_ne_zero i ((Pool.succ_iff i 0).mp s)).elim
    · rintro rfl
      have hm := B.toGroundBase.singleton
        (B.toGroundBase.pair (nat_mem B 0) (B.transitive.mem_trans (hu 0) hD))
      have hsub : ({pair (nat 0) (u 0)} : ZFSet) ⊆ prod ZFSet.omega D := by
        intro z hz
        rw [mem_singleton.mp hz]
        exact pair_mem_prod.mpr ⟨nat_omega 0, hu 0⟩
      refine ⟨_, (hpow _ hm).mpr hsub, mem_singleton.mpr rfl, ?_⟩
      exact fun _ _ _ _ h => .inl (pair_inj.mp (mem_singleton.mp h))
  | succ n ih =>
    constructor
    · rintro ⟨H, hh, he, spec⟩
      rcases spec _ (nat_omega (n+1)) _ hy he with ⟨e, _⟩ | ⟨k, hk, v, hv, s, h, r⟩
      · exact (Nat.succ_ne_zero _ (nat_injective e)).elim
      · obtain ⟨i, rfl⟩ := Pool.omega_cases hk
        have ei := Nat.succ.inj ((Pool.succ_iff _ _).mp s)
        subst i
        have ev := (ih hv).mp ⟨H, hh, h, spec⟩
        subst v
        exact single _ _ _ (hs n) r
    · rintro rfl
      obtain ⟨H, hh, he, spec⟩ := (ih (hu n)).mpr rfl
      have hhW := B.transitive.mem_trans hh hK
      have hm := Pool.insert_mem B.toGroundBase
        (B.toGroundBase.pair (nat_mem B (n+1)) (B.transitive.mem_trans (hu (n+1)) hD)) hhW
      have hsub : insert (pair (nat (n+1)) (u (n+1))) H ⊆ prod ZFSet.omega D := by
        intro z hz
        rcases mem_insert_iff.mp hz with rfl | hz'
        · exact pair_mem_prod.mpr ⟨nat_omega _, hu _⟩
        · exact ((hpow _ hhW).mp hh) hz'
      refine ⟨_, (hpow _ hm).mpr hsub, mem_insert _ _, ?_⟩
      intro j hj v hv h
      rcases mem_insert_iff.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := pair_inj.mp h
        exact .inr ⟨_, nat_omega n, _, hu n, (Pool.succ_iff _ _).mpr rfl,
          mem_insert_of_mem _ he, hs n⟩
      · rcases spec _ hj _ hv h with h0 | ⟨k, hk, a, ha, es, eh, er⟩
        · exact .inl h0
        · exact .inr ⟨k, hk, a, ha, es, mem_insert_of_mem _ eh, er⟩

end StreamOps

theorem recursion_of_bounded :
    ∀ R ∈ W,
      (∀ x y z, pair x y ∈ R → pair x z ∈ R → y = z) →
      (∀ x y, pair x y ∈ R → ∃ z, pair y z ∈ R) →
      ∀ x y, pair x y ∈ R →
        ∃ u : ℕ → ZFSet.{0}, graph u ∈ W ∧ u 0 = x ∧ ∀ n, pair (u n) (u (n+1)) ∈ R := by
  intro R hR single closed x y hxy
  let Active := {a : ZFSet.{0} // ∃ v, pair a v ∈ R}
  choose nextVal edge using fun a : Active => a.property
  let step : Active → Active := fun a => ⟨nextVal a, closed _ _ (edge a)⟩
  let init : Active := ⟨x, y, hxy⟩
  let u (n : ℕ) := ((step^[n]) init).val
  have hs (n : ℕ) : pair (u n) (u (n+1)) ∈ R := by
    simp only [u, Function.iterate_succ_apply']
    exact edge _
  let D := ZFSet.sUnion (ZFSet.sUnion R)
  have hu (n : ℕ) : u n ∈ D := child_bound (hs n)
  have hD : D ∈ W := B.sUnion (B.sUnion hR)
  obtain ⟨K, hK, hpow⟩ := B.power _ (B.prod B.infinity hD)
  have hx : x ∈ W := B.transitive.mem_trans (hu 0) hD
  have ht := rel B B.infinity hD [K, D, R, x, ZFSet.omega, nat 0]
    (by simp [hK, hD, hR, hx, B.infinity, nat_mem B])
    (walkF (arg 5) (arg 6) (arg 7) (arg 8) (arg 9) (arg 10) (arg 1) (arg 0) 0)
    (by decide) (Walk K D R x) (fun _ _ _ => Iff.rfl)
  refine ⟨u, ?_, rfl, hs⟩
  suffices pairSep (Walk K D R x) ZFSet.omega D = graph u by rwa [← this]
  apply ZFSet.ext
  intro z
  rw [mem_pairSep]
  constructor
  · rintro ⟨i, hi, v, hv, rfl, h⟩
    obtain ⟨n, rfl⟩ := Pool.omega_cases hi
    have he := (walk_iff B hD hK hpow single u hu hs n hv).mp h
    exact ZFSet.mem_range.mpr ⟨n, congrArg (pair (nat n)) he⟩
  · intro hz
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_, nat_omega n, _, hu n, rfl, (walk_iff B hD hK hpow single u hu hs n (hu n)).mpr rfl⟩

end IU1082.Conventional
