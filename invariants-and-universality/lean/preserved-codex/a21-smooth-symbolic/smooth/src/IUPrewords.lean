import IUGeometry

/-! Turning balanced finite prewords into the actual untwisted permutation.
The row number after the permutation, divided by the refinement ratio, is the letter. -/
noncomputable section
open Equiv Function
namespace ToralAbC

variable {k s d : ℕ}
abbrev Slots (k s d : ℕ) := Fin k × Fin (s*d)
def rowLabel (z : Slots k s d) : Fin s := z.2.divNat

def Balanced (p : Slots k s d → Fin s) :=
  ∀ j t, Fintype.card {i : Fin k // p (i,j) = t} = k / s

private def sourceFiber (p : Slots k s d → Fin s) (t : Fin s) :
    {z // p z = t} ≃ Σ j, {i : Fin k // p (i,j) = t} where
  toFun z := ⟨z.val.2,z.val.1,z.property⟩
  invFun y := ⟨(y.2.val,y.1),y.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def targetFiber (t : Fin s) :
    {z : Slots k s d // rowLabel z = t} ≃ Fin k × Fin d where
  toFun z := (z.val.1,z.val.2.modNat)
  invFun y := ⟨(y.1,finProdFinEquiv (t,y.2)),by
    change (finProdFinEquiv.symm (finProdFinEquiv (t,y.2))).1 = t
    rw [Equiv.symm_apply_apply]⟩
  left_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change finProdFinEquiv (t,z.val.2.modNat) = z.val.2
    refine (congrArg (fun b => finProdFinEquiv (b,z.val.2.modNat)) z.property.symm).trans ?_
    exact finProdFinEquiv.apply_symm_apply _
  right_inv y := by
    refine Prod.ext rfl ?_
    change (finProdFinEquiv.symm (finProdFinEquiv (t,y.2))).2 = y.2
    rw [Equiv.symm_apply_apply]

theorem preword_permutation (p : Slots k s d → Fin s) (hp : Balanced p) (hs : s ∣ k) :
    ∃ σ : Perm (Slots k s d), ∀ z, rowLabel (σ z) = p z := by
  have hf (t : Fin s) :
      Fintype.card {z // p z = t} = Fintype.card {z : Slots k s d // rowLabel z = t} := by
    rw [Fintype.card_congr (sourceFiber p t), Fintype.card_congr (targetFiber t),
      Fintype.card_sigma,Fintype.card_prod]
    simp only [fun j => hp j t,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rw [mul_right_comm, Nat.mul_div_cancel' hs]
  let e := fun t => Fintype.equivOfCardEq (hf t)
  refine ⟨Equiv.ofFiberEquiv e,fun z => ?_⟩
  rw [Equiv.ofFiberEquiv_apply]
  exact (e (p z) _).property

variable {A : ℕ → Type} {n : ℕ} {a : Angle} {s₀ : Pos}

structure Words (A : ℕ → Type) (n : ℕ) (a : Angle) (s₀ : Pos) where
  c : Pos
  mult : s₀.val^2 ∣ c.val
  ratio : Pos
  even : Even (s₀.val*ratio.val)
  lower : ℕ
  divisor : Pos
  letters : Word A (n+1) →
    Slots (Twist.blocks n a.q * c.val) s₀.val ratio.val → Fin s₀.val
  uniform : ∀ w, Balanced (letters w)

namespace Words
variable (D : Words A n a s₀)
theorem divides : s₀.val ∣ Twist.blocks n a.q * D.c.val :=
  dvd_mul_of_dvd_right (Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) D.mult) _

def instruction : Instruction A n a s₀ where
  c := D.c
  mult := D.mult
  rows := ⟨s₀.val*D.ratio.val,Nat.mul_pos s₀.property D.ratio.property⟩
  divides := dvd_mul_right _ _
  even := D.even
  lower := D.lower
  divisor := D.divisor
  perm w := (preword_permutation _ (D.uniform w) D.divides).choose

theorem reads (w : Word A (n+1)) (z : Slots (Twist.blocks n a.q * D.c.val) s₀.val D.ratio.val) :
    rowLabel (k := Twist.blocks n a.q * D.c.val) (s := s₀.val) (d := D.ratio.val)
      (D.instruction.perm w z) = D.letters w z :=
  (preword_permutation _ (D.uniform w) D.divides).choose_spec z
end Words

structure Book (A : ℕ → Type) where
  initial : Angle
  rows : Pos
  words : ∀ n a s, List (Pos × Pos × Pos) → Words A n a s

def Book.program (B : Book A) : Program A :=
  ⟨B.initial,B.rows,fun n a s L => (B.words n a s L).instruction⟩

def Book.entry [∀ i, Finite (A i)] (B : Book A) (e : Tolerances) (n : ℕ) :=
  let U := B.program.phase e n
  B.words n U.a U.s U.past

end ToralAbC

namespace ToralAbC
noncomputable section

/-- A concrete check of inhabitance of the finite input type. No mixing or
classification property is asserted for this example. -/
theorem balanced_exists {k s : ℕ} (d : ℕ) (h : s ∣ k) :
    ∃ p : Slots k s d → Fin s, Balanced p := by
  let e : Fin k ≃ Fin s × Fin (k/s) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_prod,Nat.mul_div_cancel' h])
  refine ⟨fun z => (e z.1).1,?_⟩
  intro j t
  let w : {i : Fin k // (e i).1 = t} ≃ Fin (k/s) := {
    toFun i := (e i.val).2
    invFun i := ⟨e.symm (t,i),by simp⟩
    left_inv i := by
      apply Subtype.ext
      change e.symm (t,(e i.val).2) = i.val
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext i.property.symm rfl
    right_inv i := by simp }
  exact (Fintype.card_congr w).trans (Fintype.card_fin _)

theorem book_nonempty (A : ℕ → Type) : Nonempty (Book A) := by
  refine ⟨⟨⟨0,1,by decide,by decide⟩,⟨2,by decide⟩,?_⟩⟩
  intro n a s _
  have h : s.val ∣ Twist.blocks n a.q * s.val^2 :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  let p := (balanced_exists 2 h).choose
  have hp := (balanced_exists 2 h).choose_spec
  exact ⟨⟨s.val^2,pow_pos s.property _⟩,dvd_refl _,⟨2,by decide⟩,
    ⟨s.val,by simp only [mul_two]⟩,0,⟨1,by decide⟩,fun _ => p,fun _ => hp⟩

def geometric : Tolerances where
  ε n := (1/8:ℝ)^n
  pos _ := by positivity
  sum := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  small n := by
    unfold tail
    simp only [pow_add]
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have h : 0 < (1/8:ℝ)^n := by positivity
    linarith

end
end ToralAbC
