module

public import Compress

/-!
The i-th pasting has cardinal budget 2^(C^i). A single palette
handles the horizontal radii for the entire sequence of pastings.
-/
@[expose] public section
noncomputable section
namespace Weiss.Lift
open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [Countable G] {K : Subgroup G}
  {S T U : Set G} {a b e i C : ℕ}

def radius (D : ℕ) := D+2+(D+2)+(D+2)+1

def level (C i : ℕ) := 2^(C^i)

theorem levelStart (C : ℕ) : level C 0 = 2 := by simp [level]

theorem levelNext (C i : ℕ) : level C (i+1) = level C i ^ C := by
  unfold level
  rw [pow_succ C i,pow_mul]

theorem levelMono (p : 0 < C) : Monotone (level C) :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right p h)

theorem levelLarge (p : 0 < C) (i : ℕ) : 2 ≤ level C i :=
  (levelStart C).symm.le.trans (levelMono p (Nat.zero_le i))

theorem room (C e : ℕ) : ∃ x : ℕ, 2 ≤ x ∧ level C (x^e) ≤ tower 3 x := by
  let b := C+2*e+1
  let a := b+b
  have h : C+a*e ≤ 2^a := by
    have l : C ≤ b+1 := by unfold b; omega
    have t : 2*e ≤ b+1 := by unfold b; omega
    have low : C+a*e ≤ (b+1)*(b+1) := by
      rw [show (b+1)*(b+1) = (b+1)+b*(b+1) by ring,show a*e = b*(2*e) by unfold a; ring]
      exact Nat.add_le_add l (Nat.mul_le_mul_left _ t)
    exact low.trans ((Nat.mul_le_mul (power_two_bound b) (power_two_bound b)).trans (pow_add _ _ _).ge)
  refine ⟨2^a,(show 2 ≤ a+1 by unfold a b; omega).trans (power_two_bound _),?_⟩
  change 2^(C^((2^a)^e)) ≤ 2^(2^(2^(2^a)))
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.pow_le_pow_left (Nat.le_of_succ_le (power_two_bound C)) _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [← pow_mul]
  exact (Nat.mul_le_mul_right _ (Nat.le_of_succ_le (power_two_bound C))).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h)

theorem radiusRate : Controlled radius :=
  let s := Controlled.id.add (.const 2)
  ((s.add s).add s).add (.const 1)

omit [Countable G] in
theorem growth (nil : LocallyNilpotent K) (hs : Test S) (sk : S ⊆ (K : Set G))
    (T : Set G) (e : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ i, radius (level C i) ≤ level C (i+1) ∧
      enlarged (localS S (level C i)) T (level C i) ((radius (level C i))^e) ≤ level C (i+1) := by
  obtain ⟨d,b⟩ := localGrowth nil hs sk
  have z := ((Controlled.id.add (.const 2)).add (.const 1)).power d
  obtain ⟨j,w⟩ := radiusRate.add (Controlled.id.add
    (((Controlled.const T.ncard).mul (z.power 2)).mul (radiusRate.power e)))
  refine ⟨j+1,Nat.succ_pos _,fun i => ?_⟩
  let D := level (j+1) i
  have t := levelLarge (Nat.succ_pos j) i
  have l : radius D + (D+T.ncard*((D+2+1)^d)^2*(radius D)^e) ≤ level (j+1) (i+1) :=
    (w D t).trans (by rw [levelNext]; exact Box.power_up t (Nat.le_succ _))
  have s : (localS S D).ncard ≤ (D+2+1)^d := by
    simpa only [one_mul,localS] using b (D+2)
  refine ⟨le_trans (Nat.le_add_right _ _) l,?_⟩
  apply le_trans _ (le_trans (Nat.le_add_left _ _) l)
  exact max_le (Nat.le_add_right _ _) (le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s 2))) (Nat.le_add_left _ _))

theorem ready (ha : BorelAction G X) (nil : LocallyNilpotent K) [K.Normal]
    (hs : Test S) (sk : S ⊆ (K : Set G)) (hu : U.Finite) (C : ℕ) :
    ∃ n : ℕ, ∃ f : X → Fin n, Fibers f ∧
      ∀ t ∈ U, Blocks K t (S^(level C n)) f := by
  obtain ⟨e,h⟩ := simultaneous ha nil hs sk hu 3
  obtain ⟨x,t,v⟩ := room C e
  obtain ⟨f,m,z⟩ := h x t
  refine ⟨_,f,m,?_⟩
  intro u l
  obtain ⟨B,d,s,b⟩ := z u l
  exact ⟨B,d,s,fun x y a => b _ _ (a.mono (pow_subset_pow_right hs.one v))⟩

end Weiss.Lift
