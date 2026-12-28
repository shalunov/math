import IU13BBoundEach

namespace IU13B1.Bound
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}

open InternalTree.SyntaxAll
variable {α β : Property} {W₁ W₂ : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop} {env : Env M}
variable {Φ : (N : ZFCModel.{0}) → Env N → N.obj → Prop}


def Both (α : Property) := Portable α ∧ Portable (fun M s => ¬ α M s)

theorem two (a : Both α) (e : ∀ M s, α M s ↔ β M s) : Both β :=
  ⟨equiv a.1 e,equiv a.2 fun M s => not_congr (e M s)⟩

theorem positive (i j : Nat) : Both (fun M s => M.mem (s i) (s j)) :=
  ⟨mem i j,nmem i j⟩

theorem flip (a : Both α) : Both (fun M s => ¬α M s) :=
  ⟨a.2,equiv a.1 fun _ _ => not_not.symm⟩

theorem all_of (a : Both α) (b : Both β) : Both (fun M s => α M s ∧ β M s) :=
  ⟨conj a.1 b.1,equiv (disj a.2 b.2) fun _ _ => not_and_or.symm⟩

theorem one_of (a : Both α) (b : Both β) : Both (fun M s => α M s ∨ β M s) :=
  ⟨disj a.1 b.1,equiv (conj a.2 b.2) fun _ _ => not_or.symm⟩

theorem implies (a : Both α) (b : Both β) : Both (fun M s => α M s → β M s) :=
  two (one_of (flip a) b) fun _ _ => imp_iff_not_or.symm

theorem same (a : Both α) (b : Both β) : Both (fun M s => α M s ↔ β M s) :=
  two (all_of (implies a b) (implies b a)) fun _ _ => iff_iff_implies_and_implies.symm

theorem every (i : Nat) (h : Both (fun M s => Φ M (fun k => s (k+1)) (s 0))) :
    Both (fun M s => ∀ x, M.mem x (s i) → Φ M s x) := by
  refine ⟨each i h.1,?_⟩
  have a : Portable (fun M s => ∃ x, M.mem x (s i) ∧ ¬ Φ M s x) := by
    apply Bound.some
    exact conj (mem 0 (i+1)) h.2
  exact equiv a fun _ _ => by simp only [not_forall,exists_prop]

theorem found (i : Nat) (h : Both (fun M s => Φ M (fun k => s (k+1)) (s 0))) :
    Both (fun M s => ∃ x, M.mem x (s i) ∧ Φ M s x) := by
  have a : Both (fun M s => ∀ x, M.mem x (s i) → ¬ Φ M s x) := by
    apply every
    exact flip h
  exact two (flip a) fun _ _ => by simp only [not_forall,exists_prop,not_not]

end IU13B1.Bound
