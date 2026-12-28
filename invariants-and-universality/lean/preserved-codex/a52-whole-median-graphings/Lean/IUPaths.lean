import IURows
import MedianTransport

/-!
Finite labeled paths. A single oriented edge is allowed to carry more
than one available label. This accommodates stabilizers directly. We
also give the usual measurable single-label version below.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}

open Weiss
variable {Γ : Type*} [Group Γ] {R : Γ → X → X → Prop}

/-- Concatenate edge labels by multiplying on the left. -/
inductive Travel (R : Γ → X → X → Prop) (x : X) : X → Γ → Prop
  | nil : Travel R x x 1
  | add {y z : X} {g s : Γ} : Travel R x y g → R s y z → Travel R x z (s*g)

namespace Travel
variable {x y z : X} {s t : Γ}

theorem one (h : R s x y) : Travel R x y s := by
  simpa using (Travel.add (Travel.nil (R:=R)) h)

theorem chain (p : Travel R x y s) (q : Travel R y z t) : Travel R x z (t*s) := by
  induction q with
  | nil => simpa
  | add _ e ih => rw [mul_assoc]; exact .add ih e

theorem reverse (inv : ∀ s x y, R s x y → R s⁻¹ y x) (p : Travel R x y s) :
    Travel R y x s⁻¹ := by
  induction p with
  | nil => rw [inv_one]; exact .nil
  | add _ e ih =>
    rw [mul_inv_rev]
    exact (one (inv _ _ _ e)).chain ih

def lengthTest (R : Γ → X → X → Prop) : ℕ → X → X → Γ → Prop :=
  Nat.rec (motive:=fun _ => X → X → Γ → Prop) (fun x y g => x = y ∧ g = 1)
    (fun _ prev x z g => ∃ (s : Γ) (y : X), prev x y (s⁻¹*g) ∧ R s y z)

theorem iff_len : Travel R x y s ↔ ∃ n, lengthTest R n x y s := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0,rfl,rfl⟩
    | add p e ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,_,_,by rw [inv_mul_cancel_left]; exact hn,e⟩
  · rintro ⟨n,hn⟩
    induction n generalizing y s with
    | zero => obtain ⟨rfl,rfl⟩ := hn; exact .nil
    | succ n ih =>
      obtain ⟨g,z,a,b⟩ := hn
      simpa using (Travel.add (ih a) b)

end Travel

variable [MeasurableSpace X]

/-- The path law only rules out displacement by an identity-labeled
path. It does not require distinct labels to have distinct endpoints. -/
structure Coding (G : SimpleGraph X) (Γ : Type*) [Group Γ] where
  labels : Finset Γ
  edge : Γ → X → X → Prop
  describes : ∀ x y, G.Adj x y ↔ ∃ s, edge s x y
  small : ∀ s x y, edge s x y → s ∈ labels
  rev : ∀ s x y, edge s x y → edge s⁻¹ y x
  meas : ∀ s, BorelRel (edge s)
  law : ∀ x y, Travel edge x y 1 → x = y

namespace Coding
variable [Countable Γ] (A : Coding G Γ)

def paths : PathLabels X Γ where
  P := Travel A.edge
  enum := (exists_surjective_nat Γ).choose
  onto := (exists_surjective_nat Γ).choose_spec
  empty _ := Travel.nil
  rev := Travel.reverse A.rev
  join := Travel.chain
  identity := A.law _ _

theorem reach {x y : X} {s : Γ} (p : A.paths.P x y s) : G.Reachable x y := by
  change Travel A.edge x y s at p
  induction p with
  | nil => exact .rfl
  | add _ e ih => exact ih.trans ((A.describes _ _).mpr ⟨_,e⟩).reachable

theorem word {x y : X} {r : ℕ} (l : Near G r x y) :
    ∃ s ∈ PathLabels.words A.labels r, A.paths.P x y s := by
  induction r generalizing y with
  | zero =>
    obtain rfl := near_zero.mp l
    exact ⟨1,by simp [PathLabels.words],A.paths.empty x⟩
  | succ r ih =>
    rw [PathLabels.words]
    by_cases h : Near G r x y
    · obtain ⟨s,t,p⟩ := ih h
      exact ⟨s,mem_union_left _ t,p⟩
    rcases near_succ.mp (near_symm l) with e|⟨z,e,n⟩
    · subst y
      exact (h (near_self _ _ _)).elim
    obtain ⟨s,hs,p⟩ := ih (near_symm n)
    obtain ⟨t,q⟩ := (A.describes _ _).mp e.symm
    exact ⟨t*s,mem_union_right _
      (mem_image.mpr ⟨(s,t),mem_product.mpr ⟨hs,A.small _ _ _ q⟩,rfl⟩),
      A.paths.join p (Travel.one q)⟩

include A
theorem degree : DegreeBound G := by
  refine ⟨A.labels.card,?_⟩
  intro x
  have one (s : Γ) : ∃ y, ∀ z, A.edge s x z → z = y := by
    by_cases h : ∃ y, A.edge s x y
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun z hz => A.paths.unique (s:=s) (Travel.one hz) (Travel.one hy)⟩
    · exact ⟨x,fun z e => (h ⟨z,e⟩).elim⟩
  choose f hf using one
  refine ⟨A.labels.image f,?_,card_image_le⟩
  intro y e
  obtain ⟨s,t⟩ := (A.describes _ _).mp e
  exact mem_image.mpr ⟨s,A.small _ _ _ t,(hf s y t).symm⟩

theorem graph : BG G :=
  A.degree.bg ((borel_ex fun s => A.meas s).congr (fun p => (A.describes p.1 p.2).symm))

variable [StandardBorelSpace X]

theorem path_m (s : Γ) : BorelRel (fun x y => A.paths.P x y s) := by
  have test (n : ℕ) (g : Γ) : BorelRel (fun x y => Travel.lengthTest A.edge n x y g) := by
    induction n generalizing g with
    | zero => exact Borel.and borel_equal (borel_const (g=1))
    | succ n ih =>
      simp only [BorelRel,Travel.lengthTest]
      refine borel_ex fun t => ?_
      exact Quant.ex A.graph.quant measurable_snd
        (P:=fun (p : X × X) y => Travel.lengthTest A.edge n p.1 y (t⁻¹*g) ∧ A.edge t y p.2)
        (fun _ _ e => ((A.describes _ _).mpr ⟨t,e.2⟩).reachable.symm)
        (((ih _).pull measurable_fst.fst measurable_snd).and
          ((A.meas t).pull measurable_snd measurable_fst.snd))
  exact (borel_ex fun n => test n s).congr (fun _ => Travel.iff_len.symm)

end Coding
end IUMedian
