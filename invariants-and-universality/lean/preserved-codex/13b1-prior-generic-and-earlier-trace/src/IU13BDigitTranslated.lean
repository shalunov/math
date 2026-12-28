import IU13BDigitInput

namespace IU13B1.Digit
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
variable {Q c₀ S₀ L₀ D₀ Q₀ H₀ F₀ P₀ K₀ A₀ : M.obj} {φ ψ : Formula}
variable {l₀ : List Formula} {params : List M.obj}

theorem Chosen.translated_read (h : Chosen L b t π v w) (c : Program M φ ψ)
    (z : Decoded M yes ψ w x y T C E r K f U a p) :
    ∃ A d, M.Map d M.omega A ∧ Readback M T C E a r π v d ∧
      ∀ {G}, ∀ g : Generic P G, ∀ W Z, Induced M T C E Z →
        Visible (checkInclusion L g) (g.name W) Z → p ∈ Z →
        let j := checkInclusion L g
        let N := extension L g
        let rd := fun s => g.name (translated L W s)
        Ask L g yes (translated L W r) (translated L W K) (translated L W f)
          (translated L W U) (translated L W a) x y ∧
        Computes N (j.j π) (j.j v) (rd r) (rd a) ∧
        (rd r = g.name t → rd a = g.name b ∧ N.mem (g.name t) (rd K) ∧
          N.atPair (rd f) (j.j x) (j.j y) ∧ sign yes (N.atPair (rd U) (g.name b) (j.j x))) ∧
        (rd a ≠ g.name b → ∃ i n, M.mem i M.omega ∧ M.mem n M.omega ∧
          StemCode.Bit M π v i n ∧ ¬(N.mem (j.j i) (rd a) ↔ N.mem (j.j i) (g.name b)) ∧
          ¬(M.app d n ∈ Z ↔ N.mem (j.j n) (g.name t))) := by
  obtain ⟨_,A,d,m,l⟩ := h.recover c z
  refine ⟨A,d,m,l,?_⟩
  intro G g W Z j v' hp ι N rd
  obtain ⟨e,q,k⟩ := exact_read L h.2.2.2.1 l g W j v' ⟨_,hp⟩
  have ask : Ask L g yes (translated L W r) (translated L W K) (translated L W f)
      (translated L W U) (translated L W a) x y := by
    unfold Ask
    simp only [name_translated]
    exact z.value j v' hp
  refine ⟨ask,e,?_,k⟩
  intro u
  have i : rd a = g.name b := q u
  rw [← u,← i]
  exact ⟨rfl,ask⟩

end IU13B1.Digit
