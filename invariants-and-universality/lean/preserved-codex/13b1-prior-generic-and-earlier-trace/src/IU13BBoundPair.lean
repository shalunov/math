import IU13BBoundDual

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


theorem subB (i j : Nat) : Both (fun M s => M.sub (s i) (s j)) := by
  apply every
  exact positive 0 (j+1)

theorem eqB (i j : Nat) : Both (fun _ s => s i = s j) := by
  apply two (all_of (subB i j) (subB j i))
  exact fun M _ => ⟨fun h => M.laws.ext _ _ fun x => ⟨h.1 x,h.2 x⟩,fun e => by
    rw [e]
    exact ⟨fun _ t => t,fun _ t => t⟩⟩

theorem pairB (k i j : Nat) : Both (fun M s => s k = M.pair (s i) (s j)) := by
  have a : Both (fun M s => M.mem (s i) (s k) ∧ M.mem (s j) (s k) ∧
      ∀ t, M.mem t (s k) → t = s i ∨ t = s j) := by
    apply all_of (positive i k)
    apply all_of (positive j k)
    apply every
    exact one_of (eqB 0 (i+1)) (eqB 0 (j+1))
  apply two a
  intro M s
  constructor
  · rintro ⟨l,r,z⟩
    exact M.laws.ext _ _ fun x => (Iff.intro (z x)
      (fun h => h.elim (fun e => e.symm ▸ l) (fun e => e.symm ▸ r))).trans
        (M.laws.pair_spec _ _ _).symm
  intro e
  rw [e]
  exact ⟨(M.laws.pair_spec _ _ _).mpr (.inl rfl),
    (M.laws.pair_spec _ _ _).mpr (.inr rfl),fun _ => (M.laws.pair_spec _ _ _).mp⟩

theorem orderB (k i j : Nat) : Both (fun M s => s k = M.ordered (s i) (s j)) := by
  have a : Both (fun M s => ∃ u, M.mem u (s k) ∧ ∃ v, M.mem v (s k) ∧
      u = M.pair (s i) (s i) ∧ v = M.pair (s i) (s j) ∧ s k = M.pair u v) := by
    apply Bound.found
    apply Bound.found
    exact all_of (pairB 1 (i+2) (i+2))
      (all_of (pairB 0 (i+2) (j+2)) (pairB (k+2) 1 0))
  apply two a
  intro M s
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,e⟩
    exact e
  intro e
  rw [e]
  exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),_,
    (M.laws.pair_spec _ _ _).mpr (.inr rfl),rfl,rfl,rfl⟩

theorem graphB (k i j : Nat) : Both (fun M s => M.atPair (s k) (s i) (s j)) := by
  have a : Both (fun M s => ∃ t, M.mem t (s k) ∧ t = M.ordered (s i) (s j)) := by
    apply Bound.found
    exact orderB 0 (i+1) (j+1)
  exact two a fun _ _ => ⟨by rintro ⟨_,h,rfl⟩;exact h,fun h => ⟨_,h,rfl⟩⟩

end IU13B1.Bound
