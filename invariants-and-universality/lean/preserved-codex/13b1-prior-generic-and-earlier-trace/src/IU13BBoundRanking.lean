import IU13BBoundTrue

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
variable {Ψ : (N : ZFCModel.{0}) → Env N → N.obj → N.obj → Prop}


def Ranking (M : ZFCModel.{0}) (o R : M.obj) :=
  ∃ T f, (∀ i, M.mem i o → ∃ a, M.mem a T ∧ M.atPair f i a) ∧
    ∀ i, M.mem i o → ∀ j, M.mem j o → M.atPair R i j →
      ∀ a, M.mem a T → M.atPair f i a → ∀ b, M.mem b T → M.atPair f j b → M.mem a b

theorem rankingP (o R : Nat) : Portable (fun M s => Ranking M (s o) (s R)) := by
  unfold Ranking
  apply Bound.some
  apply Bound.some
  apply (show ∀ α : Property, Both α → Portable α from fun _ h => h.1)
  markedFO

theorem ranked : Ranking M M.omega R ↔ Candidate.Founded M R := by
  constructor
  · rintro ⟨T,f,m,e⟩ D s ⟨i,hi⟩
    obtain ⟨A,h⟩ := M.cut T (push D (M.env f))
      (fun t => ∃ j, M.mem j (t 1) ∧ M.atPair (t 2) j (t 0)) (by int16410)
    change ∀ x, M.mem x A ↔ M.mem x T ∧ ∃ j, M.mem j D ∧ M.atPair f j x at h
    obtain ⟨a,ha,ia⟩ := m _ (s _ hi)
    obtain ⟨x,hx,first⟩ := M.laws.foundation A
      (nonempty_set ((h _).mpr ⟨ha,i,hi,ia⟩))
    obtain ⟨z,j,hj,v⟩ := (h _).mp hx
    refine ⟨j,hj,?_⟩
    intro k hk t
    obtain ⟨b,hb,kb⟩ := m _ (s _ hk)
    exact first _ (e _ (s _ hk) _ (s _ hj) t _ hb kb _ z v) ((h _).mpr ⟨hb,k,hk,kb⟩)
  intro z
  obtain ⟨T,f,t,_,m⟩ := Candidate.table z
  refine ⟨T,f,?_,?_⟩
  · intro i hi
    obtain ⟨a,c⟩ := Candidate.total z hi
    exact ⟨a,(t _).mpr ⟨_,hi,c⟩,(m _ _).mpr ⟨hi,c⟩⟩
  intro i hi j hj e a _ p b _ q
  obtain ⟨c,u,k⟩ := ((m _ _).mp q).2.children hj |>.1 _ hi e
  exact Candidate.unique z hi u ((m _ _).mp p).2 ▸ k

end IU13B1.Bound
