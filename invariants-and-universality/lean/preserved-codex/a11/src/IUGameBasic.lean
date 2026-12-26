import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Order.Filter.CountableInter

/-! Full games on natural numbers and basic cylinders in Cantor space. -/
namespace IUA11.Game
open Set Filter
abbrev X := ℕ → Bool
abbrev Play := ℕ → ℕ
abbrev Strategy := List ℕ → ℕ

def past {A : Type} (z : ℕ → A) (n : ℕ) := List.ofFn fun i : Fin n => z i.val
@[simp] theorem past_length {A : Type} (z : ℕ → A) (n : ℕ) : (past z n).length = n :=
  List.length_ofFn
@[simp] theorem past_nil {A : Type} (z : ℕ → A) : past z 0 = [] := rfl
theorem past_succ {A : Type} (z : ℕ → A) (n : ℕ) :
    past z (n+1) = past z n ++ [z n] := by
  unfold past
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem past_eq {A : Type} {z w : ℕ → A} {n : ℕ} (h : ∀ j < n, z j = w j) :
    past z n = past w n := by
  unfold past
  congr 1
  exact funext fun j => h _ j.isLt

/-- Recursively solve any simultaneous system whose next moves use only the past. -/
theorem play {A : Type} (s : List A → A) :
    ∃ z : ℕ → A, ∀ n, z n = s (past z n) := by
  let r : ℕ → List A := Nat.rec [] (fun _ l => l ++ [s l])
  let z n := s (r n)
  have hr (n) : past z n = r n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [past_succ,ih]
  exact ⟨z,fun n => by rw [hr]⟩

def follows (p : ℕ) (s : Strategy) (z : Play) := ∀ n, n % 2 = p → z n = s (past z n)

def wins (p : ℕ) (W : Set Play) :=
  ∃ s : Strategy, ∀ z : Play, follows p s z → (z ∈ W ↔ p = 0)

theorem clash {W : Set Play} (h : wins 0 W) (k : wins 1 W) : False := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  obtain ⟨z,hz⟩ := play (fun l => if l.length % 2 = 0 then a l else b l)
  have h₀ : follows 0 a z := by
    intro n hn
    exact (hz n).trans (by simp [hn])
  have h₁ : follows 1 b z := by
    intro n hn
    exact (hz n).trans (by simp [hn])
  exact one_ne_zero ((hb z h₁).mp ((ha z h₀).mpr rfl))

theorem cylinder_sub {U : Set X} (ho : IsOpen U) (hU : U.Nonempty) :
    ∃ x : X, ∃ n, PiNat.cylinder x n ⊆ U := by
  obtain ⟨x,hx⟩ := hU
  obtain ⟨s,⟨y,n,rfl⟩,_,h⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).mem_nhds_iff.mp (ho.mem_nhds hx)
  exact ⟨y,n,h⟩

theorem residual_of_prefix {P : X → Prop}
    (h : ∀ x : X, ∀ n, ∃ y ∈ PiNat.cylinder x n, ∃ m, ∀ z ∈ PiNat.cylinder y m, P z) :
    ∀ᶠ x in residual X, P x := by
  have hd : Dense (interior {x | P x}) := by
    refine dense_iff_inter_open.mpr ?_
    intro U ho hU
    obtain ⟨x,n,hx⟩ := cylinder_sub ho hU
    obtain ⟨y,hy,m,hm⟩ := h x n
    exact ⟨y,hx hy,mem_interior.mpr ⟨_,hm,PiNat.isOpen_cylinder (fun _ => Bool) y m,PiNat.self_mem_cylinder y m⟩⟩
  exact Filter.mem_of_superset (residual_of_dense_open isOpen_interior hd) interior_subset

end IUA11.Game
