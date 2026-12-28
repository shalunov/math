import IU13BDigitBuild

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

def Program (M : ZFCModel.{0}) (φ ψ : Formula) :=
  (∀ s, φ.holds M.mem s → (∃ D, Twice M (s 6) (s 5) D (s 0) (s 4) (s 9)) →
    ψ.holds M.mem s) ∧
  ∀ T, M.isTrans T → ∀ s, Inside M T s → Candidate.Sat M T M.mem s ψ →
    Candidate.Sat M T M.mem s φ ∧ ∃ D, M.mem D T ∧ Twice M (s 6) (s 5) D (s 0) (s 4) (s 9)

theorem program (M : ZFCModel.{0}) (φ : Formula) : ∃ ψ, Program M φ ψ := by
  obtain ⟨θ,t,l⟩ := upTwice M 7 6 0 1 5 10
  refine ⟨both φ (ex θ),?_,?_⟩
  · rintro s a ⟨D,h⟩
    exact (holds_both _ _ _ _).mpr ⟨a,(holds_ex _ _ _).mpr ⟨D,(t (push D s)).mpr h⟩⟩
  intro T tr s m k
  obtain ⟨a,b⟩ := (sat_both _ _ _ _ _).mp k
  obtain ⟨D,h,e⟩ := (sat_ex _ _ _ _).mp b
  exact ⟨a,D,h,l T tr _ (extend m h) e⟩

theorem Program.decoded {φ ψ : Formula} (a : Program M φ ψ)
    (grid : Grid M π) (orig : Original M π v w)
    (d : Decoded M yes ψ w x y T C E r K f U b t) :
    Decoded M yes φ w x y T C E r K f U b t ∧
      ∃ A d, M.Map d M.omega A ∧ Readback M T C E b r π v d := by
  obtain ⟨tr,n,o,i,j,k,c,e,h,l,m,u,z,p,s,g,t'⟩ := d
  have ins : Inside M T (data M C E r K f U b x y w) := by
    rintro (_|_|_|_|_|_|_|_|_|_)
    · exact z
    · exact u
    · exact m
    · exact l
    · exact h
    · exact e
    · exact c
    · exact i
    · exact j
    exact k
  obtain ⟨h₁,D,hd,h₂⟩ := a.2 _ tr _ ins s
  exact ⟨⟨tr,n,o,i,j,k,c,e,h,l,m,u,z,p,h₁,g,t'⟩,h₂.read grid orig g (tr _ hd)⟩

end IU13B1.Digit
