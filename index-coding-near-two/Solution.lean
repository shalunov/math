module

public import Fixed

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Zero-error index coding on a finite simple undirected graph
An edge means that either endpoint knows the other endpoint's message.
A decoder can be arbitrary; validity says its desired message is determined
by the broadcast and the messages it already knows.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Broadcast
variable {I : Type} {A B : Type*}

def valid (E : I → I → Prop) (C : (I → A) → B) : Prop :=
  ∀ i, ∀ x y : I → A, C x = C y → (∀ j, E i j → x j = y j) → x i = y i

def beta (E : I → I → Prop) : ℝ :=
  sInf {r : ℝ | ∃ t ℓ : ℕ, 0 < t ∧
    (∃ C : (I → Fin t → ZMod 2) → (Fin ℓ → ZMod 2), valid E C) ∧ (ℓ:ℝ)/t = r}

def vectorLinear (E : I → I → Prop) (K : Type*) [Field K] (r : ℝ) : Prop :=
  ∃ b c : ℕ, 0 < b ∧
  (∃ C : (I → Fin b → K) →ₗ[K] (Fin c → K), valid E C) ∧ (c:ℝ)/b = r

def betaLin (E : I → I → Prop) : ℝ :=
  sInf {r : ℝ | ∃ (K : Type) (k : Field K), Finite K ∧ @vectorLinear I E K k r}

def graph (E : I → I → Prop) := (∀ i j, E i j → E j i) ∧ ∀ i, ¬ E i i

/-- A bounded binary cost arbitrarily near two permits unbounded vector-linear cost,
even after jointly optimizing over every finite field and every block length. -/
theorem separation {B M : ℝ} (hB : 2 < B) (hM : 0 < M) :
    ∃ (I : Type) (_ : Finite I) (E : I → I → Prop),
      graph E ∧ 2 < beta E ∧ beta E < B ∧ M < betaLin E := by
  obtain ⟨I,hI,G,hh⟩ := Index.unbounded hB hM
  exact ⟨I,hI,G.knows,⟨G.symm,G.irrefl⟩,hh⟩

/-- One graph works simultaneously for *all* fields, finite or infinite. -/
theorem quantitative {d m : ℕ} (hd : 0 < d) (hm : m ≤ d) :
    ∃ (I : Type) (_ : Finite I) (E : I → I → Prop),
    graph E ∧ beta E = ((2*(d+m):ℕ):ℝ)/d ∧
    ∀ (K : Type*) [Field K] (r : ℝ), vectorLinear E K r →
      1 + (m:ℝ)/(36 * Real.sqrt (⌈324*(d:ℝ)*Real.log (24*d)⌉₊ : ℕ)) ≤ r := by
  obtain ⟨a,ha⟩ := Index.size_exists (p:=2) (by decide) hd
  obtain ⟨b,hb⟩ := Index.size_exists (p:=3) (by decide) hd
  letI : Fintype (GaloisField 2 a) := Fintype.ofFinite _
  letI : Fintype (GaloisField 3 b) := Fintype.ofFinite _
  let G := Index.paired (GaloisField 2 a) (GaloisField 3 b) d m
  refine ⟨_,inferInstanceAs (Finite (Index.PairGraph (GaloisField 2 a) (GaloisField 3 b) d m)),
    G.knows,⟨G.symm,G.irrefl⟩,Index.exact_rate (m:=m) hd ha hb,?_⟩
  rintro K k _ ⟨s,t,hs,⟨C,hC⟩,rfl⟩
  exact Index.join_rate_lower hd hm ha hb hs C hC

/-- At two the separation is impossible: the complement is bipartite and two scalar
transmissions always suffice, over every field. -/
theorem threshold [Finite I] {E : I → I → Prop} (hG : graph E) (h : beta E ≤ 2) :
    (∃ f : I → Fin 2, ∀ i j, i ≠ j → ¬ E i j → f i ≠ f j) ∧
    ∀ (K : Type*) [Field K], ∃ C : (I → Fin 1 → K) →ₗ[K] (Fin 2 → K), valid E C := by
  classical
  letI := Fintype.ofFinite I
  let G : Index.Graph I := ⟨E,hG.1,hG.2⟩
  obtain ⟨f,hf,hC⟩ := Index.threshold ((Index.near_two_iff G).mp h)
  exact ⟨⟨f, fun i j h₁ h₂ => hf i j ⟨h₁,h₂⟩⟩,fun K _ => ⟨_,hC K⟩⟩

/-- Unboundedness also holds at each *fixed* rational binary rate in (2,4],
parametrized as 2+2m/d with 1 ≤ m ≤ d. -/
theorem fixed {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hle : m ≤ d) (M : ℝ) :
    ∃ (I : Type) (_ : Finite I) (E : I → I → Prop),
      graph E ∧ beta E = ((2*(d+m):ℕ):ℝ)/d ∧ M < betaLin E := by
  obtain ⟨I,hI,G,hh⟩ := Index.fixed hd hm hle M
  exact ⟨I,hI,G.knows,⟨G.symm,G.irrefl⟩,hh⟩

end Broadcast

#print axioms Broadcast.separation
#print axioms Broadcast.quantitative
#print axioms Broadcast.threshold
#print axioms Broadcast.fixed
