import IU13BBoundPair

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


theorem pull (h : Portable α) (r : Nat → Nat) : Portable (fun M s => α M (s ∘ r)) := by
  obtain ⟨⟨φ,f⟩,W,e,a,b⟩ := h
  exact ⟨⟨IU11121.Extension.rename r φ,fun M s => (renamed M.mem s r φ).trans (f M _)⟩,
    fun M E D p s => W M E D p (s ∘ r),fun M E D p o => e M E D p (o ∘ r),
    fun B p s l => a B p (s ∘ r) (fun g i => l g i),fun s z w m t => b (s ∘ r) z w m t⟩

theorem shift (h : Both α) (r : Nat → Nat) : Both (fun M s => α M (s ∘ r)) :=
  ⟨pull h.1 r,pull h.2 r⟩

def Under (M : ZFCModel.{0}) (R x : M.obj) :=
  ∃ b, M.mem b R ∧ ∃ c, M.mem c b ∧ M.mem x c

theorem parts (h : M.atPair R x y) : Under M R x ∧ Under M R y := by
  have a : M.mem (M.pair x y) (M.ordered x y) := (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  exact ⟨⟨_,h,_,a,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
    ⟨_,h,_,a,(M.laws.pair_spec _ _ _).mpr (.inr rfl)⟩⟩

theorem under (i : Nat) (h : Both (fun M s => Φ M (fun k => s (k+1)) (s 0))) :
    Both (fun M s => ∃ x, Under M (s i) x ∧ Φ M s x) := by
  have a : Both (fun M s => ∃ b, M.mem b (s i) ∧ ∃ c, M.mem c b ∧ ∃ x, M.mem x c ∧ Φ M s x) := by
    apply Bound.found
    apply Bound.found
    apply Bound.found
    exact shift h (push 0 (fun j => j+3))
  apply two a
  intro M s
  constructor
  · rintro ⟨_,l,_,z,_,k,y⟩
    exact ⟨_,⟨_,l,_,z,k⟩,y⟩
  rintro ⟨_,⟨_,l,_,z,k⟩,y⟩
  exact ⟨_,l,_,z,_,k,y⟩

end IU13B1.Bound
