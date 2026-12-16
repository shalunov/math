module

public import BellOutcome
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

/-! Density-matrix semantics for the bilateral protocol. Each branch
visits input amplitudes at separate local basis addresses, with one
Walsh character at each laboratory and one phase correction. -/
open Matrix Finset
noncomputable section
namespace Marginal.Hash

abbrev Table (X : Type) := X → X → ℂ
abbrev Record (D : Type) := Pair D × Pair D

variable {X Y T : Type} [Fintype T]
def lift (read : Y → T → X) (q : Y → T → ℂ) : Table X →ₗ[ℂ] Table Y where
  toFun ρ := fun a b => ∑ i, ∑ j, q a i * ρ (read a i) (read b j) * star (q b j)
  map_add' ρ σ := by
    funext a b
    simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c ρ := by
    funext a b
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring

lemma lift_pure (f : Y → T → X) (q : Y → T → ℂ) (v : X → ℂ) (a b : Y) :
    lift f q (fun x y => v x * star (v y)) a b =
    (∑ i, q a i * v (f a i)) * star (∑ j, q b j * v (f b j)) := by
  simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

variable {D : Type} [Fintype D] [DecidableEq D]

/-- x and y are S,T records of the two laboratories, in that order. -/
def address (C : Code D) (r : Record D) (a e : Pair D) : Pair (Raw D) :=
  (undo C.F C.G (triple a.1 e.1 r.1.1),
   undo C.F C.G (triple (a.2+C.bit (r.1.1+r.2.1)) e.2 r.2.1))

def character (C : Code D) (r : Record D) (a e : Pair D) :=
  sign (a.1 ⬝ᵥ C.phase (r.1.2+r.2.2)) * (sign (e.1 ⬝ᵥ r.1.2)*sign (e.2 ⬝ᵥ r.2.2))

def applyRecord (C : Code D) (r : Record D) :
    Table (Pair (Raw D)) →ₗ[ℂ] Table (Pair D) :=
  lift (address C r) (character C r)

def pureWord (x y : Word D) (a : Pair D) := ket x y a.1 a.2

lemma raw_amplitude (C : Code D) (x y : Word (Raw D)) (r : Record D) (a : Pair D) :
    (∑ e, character C r a e * pureWord x y (address C r a e)) =
        corrected C x y r.1.1 r.2.1 r.1.2 r.2.2 a := by
  rw [Fintype.sum_prod_type]
  simp only [corrected,branch,Finset.mul_sum,character,pureWord,address,mul_assoc]

lemma apply_outer (C : Code D) (x y : Word (Raw D)) (r : Record D) (a b : Pair D) :
    applyRecord C r (outer x y) a b =
      corrected C x y r.1.1 r.2.1 r.1.2 r.2.2 a *
      star (corrected C x y r.1.1 r.2.1 r.1.2 r.2.2 b) := by
  change lift (address C r) (character C r)
    (fun a b => pureWord x y a * star (pureWord x y b)) a b = _
  rw [lift_pure,raw_amplitude,raw_amplitude]

def process (C : Code D) : Table (Pair (Raw D)) →ₗ[ℂ] Table (Pair D) :=
  ((Fintype.card (Word D) : ℂ)^2)⁻¹ • ∑ r, applyRecord C r

lemma dim_raw (D : Type) [Fintype D] [DecidableEq D] :
    (Fintype.card (Word (Raw D)):ℂ) = (Fintype.card (Word D):ℂ)^3 := by
  simp only [Word,Raw,Aux,Fintype.card_fun,Fintype.card_sum,pow_add]
  push_cast; ring

lemma projector_eq (x y : Word D) :
    projector x y = (Fintype.card (Word D):ℂ)⁻¹ • outer x y := by
  funext a b; simp only [projector,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma process_projector (C : Code D) (x y : Word (Raw D)) :
    process C (projector x y) = relay C x y := by
  rw [projector_eq,map_smul,dim_raw]
  funext a b
  simp only [process,LinearMap.smul_apply,LinearMap.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,apply_outer,Record,Pair,Fintype.sum_prod_type,relay]
  rw [div_eq_mul_inv,← mul_assoc,← mul_inv_rev,← pow_add]; ring

#print axioms process_projector
end Marginal.Hash
end
