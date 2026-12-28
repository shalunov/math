module

public import Stable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Polynomial rank on a finite sample. Degree means degree in each
individual horizontal variable. All constants and samples may change
with the chart.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

variable {d h k n : ℕ} {I X : Type*} {v : I → Vec h} {f g : I → ℚ}

def monomial (v : I → Vec h) (k : ℕ) (a : Fin h → Fin (k+1)) (i : I) :=
  ∏ j, (v i j : ℚ)^(a j).val

def Degree (v : I → Vec h) (k : ℕ) (f : I → ℚ) :=
  f ∈ Submodule.span ℚ (range (monomial v k))

namespace Degree

theorem congr (u : Degree v k f) (e : ∀ i, f i = g i) : Degree v k g :=
  (funext e : f = g) ▸ u

theorem larger (u : Degree v k f) (e : k ≤ n) : Degree v n f := by
  refine Submodule.span_mono ?_ u
  rintro _ ⟨a,rfl⟩
  exact ⟨fun i => Fin.castLE (Nat.succ_le_succ e) (a i),rfl⟩

theorem scale (u : Degree v k f) (r : ℚ) : Degree v k (fun i => r*f i) :=
  Submodule.smul_mem _ r u

theorem const (r : ℚ) : Degree v k (fun _ => r) := by
  have p : Degree v k (monomial v k (fun _ => 0)) := Submodule.subset_span (mem_range_self _)
  exact (p.scale r).congr fun _ => by simp [monomial]

theorem add (u : Degree v k f) (w : Degree v k g) : Degree v k (fun i => f i+g i) :=
  Submodule.add_mem _ u w

theorem sub (u : Degree v k f) (w : Degree v k g) : Degree v k (fun i => f i-g i) :=
  Submodule.sub_mem _ u w

theorem sum {J : Type*} (s : Finset J) (u : J → I → ℚ)
    (p : ∀ j ∈ s, Degree v k (u j)) : Degree v k (fun i => ∑ j ∈ s, u j i) := by
  have a : Degree v k (∑ j ∈ s, u j) := Submodule.sum_mem _ p
  exact a.congr fun _ => Finset.sum_apply _ _ _

theorem coord (v : I → Vec h) (j : Fin h) : Degree v 1 (fun i => v i j) := by
  let a := fun s : Fin h => if s = j then (1 : Fin 2) else 0
  have p : Degree v 1 (monomial v 1 a) := Submodule.subset_span (mem_range_self _)
  refine p.congr fun i => ?_
  rw [monomial,Finset.prod_eq_single j]
  · simp [a]
  · intro b _ e
    simp [a,e]
  simp

theorem mul (u : Degree v k f) (w : Degree v n g) : Degree v (k+n) (fun i => f i*g i) := by
  let S := Submodule.span ℚ (range (monomial v (k+n)))
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ S) ?_ ?_ ?_ ?_ ?_ ?_ ?_ u w
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    let c (i : Fin h) : Fin (k+n+1) := ⟨(a i).val+(b i).val,by omega⟩
    apply Submodule.subset_span
    refine ⟨c,funext fun i => ?_⟩
    simp only [monomial,c,pow_add,Finset.prod_mul_distrib,Pi.mul_apply]
  · exact fun y _ => by rw [zero_mul]; exact S.zero_mem
  · exact fun x _ => by rw [mul_zero]; exact S.zero_mem
  · exact fun _ _ _ _ _ _ a b => by rw [add_mul]; exact S.add_mem a b
  · exact fun _ _ _ _ _ _ a b => by rw [mul_add]; exact S.add_mem a b
  · exact fun r _ _ _ _ a => by rw [smul_mul_assoc]; exact S.smul_mem r a
  exact fun r _ _ _ _ a => by rw [mul_smul_comm]; exact S.smul_mem r a

theorem pow (u : Degree v k f) (n : ℕ) : Degree v (k*n) (fun i => f i^n) := by
  induction n with
  | zero => exact (const 1).congr fun _ => (pow_zero _).symm
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (ih.mul u).congr fun _ => (pow_succ _ _).symm

theorem rank [Fintype I] {a : I → I → ℚ} (p : ∀ i, Degree v k (a i))
    (u : LinearIndependent ℚ a) : Fintype.card I ≤ (k+1)^h := by
  let S := Submodule.span ℚ (range (monomial v k))
  let b (i) : S := ⟨a i,p i⟩
  have z : LinearIndependent ℚ b := LinearIndependent.of_comp S.subtype u
  have e := z.fintype_card_le_finrank.trans (finrank_range_le_card (R := ℚ) (monomial v k))
  simpa only [Fintype.card_fun,Fintype.card_fin] using e

end Degree

theorem Form.degree {V : Vars X} {f : X → ℚ} (p : Form V f) : ∃ b : ℕ,
    ∀ {I : Type} (v : I → Vec h) (s : I → X) (n : ℕ),
    (∀ u ∈ V, Degree v n (fun i => u (s i))) → Degree v (n*b) (fun i => f (s i)) := by
  induction p with
  | var h => exact ⟨1,fun v s n t => by rw [mul_one]; exact t _ h⟩
  | const r => exact ⟨0,fun _ _ _ _ => .const _⟩
  | add _ _ a b =>
    obtain ⟨j,u⟩ := a
    obtain ⟨k,w⟩ := b
    exact ⟨j+k,fun v s n t => ((u v s n t).larger (Nat.mul_le_mul_left n
      (Nat.le_add_right _ _))).add ((w v s n t).larger (Nat.mul_le_mul_left n (Nat.le_add_left _ _)))⟩
  | mul _ _ a b =>
    obtain ⟨j,u⟩ := a
    obtain ⟨k,w⟩ := b
    exact ⟨j+k,fun v s n t => by rw [mul_add]; exact (u v s n t).mul (w v s n t)⟩

def Complexity (v : I → Vec h) (k : ℕ) (z : I → Vec d) :=
  ∀ i, Degree v k (fun u => (z u i : ℚ))

theorem Regular.degree {V : Vars X} {z : X → Vec d} (p : Regular V z) : ∃ b : ℕ,
    ∀ {I : Type} (v : I → Vec h) (s : I → X) (n : ℕ),
    (∀ u ∈ V, Degree v n (fun i => u (s i))) → Complexity v (n*b) (fun i => z (s i)) := by
  choose b u using fun i => (Form.degree (h := h) (p i))
  obtain ⟨m,t⟩ := (finite_range b).bddAbove
  exact ⟨m,fun v s n hv j =>
    (u j v s n hv).larger (Nat.mul_le_mul_left _ (t (mem_range_self _)))⟩

end Weiss.Box
