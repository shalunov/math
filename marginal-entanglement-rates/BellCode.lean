module

public import BellVolume
public import Mathlib.Data.Fintype.Sum

@[expose] public section


/-! A two-step bilateral binary shear code. First sacrifice S in the
computational basis to decode x on D and T. Then sacrifice T in the
Hadamard basis to decode the *changed* phase on D. Both answers are
ordinary deterministic functions of the respective public syndromes. -/
open Matrix Finset
noncomputable section
namespace Marginal.Hash
abbrev Aux (D : Type) := D ⊕ D
abbrev Raw (D : Type) := Aux D ⊕ D
variable {D : Type} [Fintype D] [DecidableEq D]

def left {I J : Type} (x : Word (I ⊕ J)) : Word I := fun i => x (.inl i)
def right {I J : Type} (x : Word (I ⊕ J)) : Word J := fun j => x (.inr j)

def bitRead (F : Rows D (Aux D)) (x : Word (Raw D)) := readout F (left x) (right x)
def bitOut (G : Rows D D) (x : Word (Raw D)) :=
  left (left x) + Gᵀ *ᵥ right (left x)
def phaseLift (F : Rows D (Aux D)) (y : Word (Raw D)) :=
  left y + Fᵀ *ᵥ right y
def phaseRead (F : Rows D (Aux D)) (G : Rows D D) (y : Word (Raw D)) :=
  readout G (left (phaseLift F y)) (right (phaseLift F y))
def phaseOut (F : Rows D (Aux D)) (y : Word (Raw D)) := left (phaseLift F y)

lemma decoder {X M Y : Type} [Zero Y] (U : Finset X) (s : X → M) (d : X → Y)
    (h : ∀ x ∈ U, ∀ y ∈ U, s x = s y → d x = d y) :
    ∃ f : M → Y, ∀ x ∈ U, f (s x) = d x := by
  classical
  have aux (m : M) : ∃ v : Y, ∀ x ∈ U, s x = m → v = d x := by
    by_cases hm : ∃ y ∈ U, s y = m
    · obtain ⟨y,hy,he⟩ := hm
      exact ⟨d y,fun x hx e => h y hy x hx (he.trans e.symm)⟩
    · exact ⟨0,fun x hx e => absurd ⟨x,hx,e⟩ hm⟩
  choose f hf using aux
  exact ⟨f,fun x hx => hf _ x hx rfl⟩

structure Code (D : Type) where
  F : Rows D (Aux D)
  G : Rows D D
  bit : Word D → Word D
  phase : Word D → Word D

def Works (C : Code D) (k : ℕ) : Prop :=
  (∀ x, wt x ≤ k → C.bit (bitRead C.F x) = bitOut C.G x) ∧
  (∀ y, wt y ≤ k → C.phase (phaseRead C.F C.G y) = phaseOut C.F y)

theorem code_exists {k : ℕ} (hk : 0 < k) (hd : Fintype.card D = 32*k) :
    ∃ C : Code D, Works C k := by
  have hi : Fintype.card (Raw D) = 96*k := by
    simp only [Raw,Aux,Fintype.card_sum,hd]
    omega
  let U := ball (Raw D) k
  have h : U.card^2 < 2^Fintype.card D := by rw [hd]; exact ball_bound _ hk hi
  obtain ⟨F,hF⟩ := resolving left right U h
  obtain ⟨G,hG⟩ := resolving (fun y => left (phaseLift F y))
    (fun y => right (phaseLift F y)) U h
  obtain ⟨bit,hb⟩ := decoder U (bitRead F) (bitOut G) (by
    intro x hx y hy he
    unfold bitOut
    rw [hF x hx y hy he])
  obtain ⟨phase,hp⟩ := decoder U (phaseRead F G) (phaseOut F) hG
  exact ⟨⟨F,G,bit,phase⟩,fun x hx => hb x (by simpa [U,ball] using hx),
    fun y hy => hp y (by simpa [U,ball] using hy)⟩

#print axioms code_exists
end Marginal.Hash
end
