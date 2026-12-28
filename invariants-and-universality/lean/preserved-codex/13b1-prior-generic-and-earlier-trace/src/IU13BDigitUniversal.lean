import IU13BDigitRule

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

open IU13B2.Dyadic.Cross

theorem universal [Countable M.obj] (L : Presentation P) (m : M.Map d M.omega A)
    (a : ∀ {G}, ∀ g : Generic P G, real (extension L g) (g.name b) ∧
      ∀ i, M.mem i M.omega → (g.mem (check L g i) (g.name b) ↔ Scan M π v (Stream M d G) i)) :
    ∃ w, real M w ∧ Original M π v w ∧ Rule M L.carrier L.edges (M.power L.carrier) b w := by
  obtain ⟨w,R,hw,c,z⟩ := binary M π v
  obtain ⟨j,h⟩ := Motion.matrix M L.carrier d π v
  have t : Ticks M M.omega := ⟨M.pred,⟨_,rfl,M.laws.infinity.1.1⟩,fun _ k =>
    ⟨_,rfl,M.laws.infinity.1.2 _ k⟩⟩
  refine ⟨w,hw,⟨R,c,z⟩,_,A,d,R,j,t,m,c,(table_iff z).mpr h,echoes L ?_⟩
  intro G g
  obtain ⟨p,hp⟩ := g.nonempty
  have vv : Visible (checkInclusion L g) (filterObj L g) G := filter_mem L g
  obtain ⟨y,k⟩ := Motion.read_matrix vv hp (full_induced L g M.empty) m h
  rw [interpret_name] at y
  have u := a g
  apply real_digit L g u.1 y
  intro i hi
  have q := k i hi
  rw [interpret_name] at q
  exact (u.2 _ hi).trans q.symm

def Syntax (M : ZFCModel.{0}) (θ : Formula) :=
  (∀ s, (∃ D, Rule M (s 6) (s 5) D (s 0) (s 9)) → θ.holds M.mem s) ∧
  ∀ T, M.isTrans T → ∀ s, Inside M T s → Candidate.Sat M T M.mem s θ →
    ∃ D, M.mem D T ∧ Rule M (s 6) (s 5) D (s 0) (s 9)

theorem syntax_exists (M : ZFCModel.{0}) : ∃ θ, Syntax M θ := by
  obtain ⟨ψ,t,l⟩ := upRule M 7 6 0 1 10
  refine ⟨ex ψ,?_,?_⟩
  · rintro s ⟨D,h⟩
    exact (holds_ex _ _ _).mpr ⟨D,(t (push D s)).mpr h⟩
  intro T tr s m k
  obtain ⟨D,h,e⟩ := (sat_ex _ _ _ _).mp k
  exact ⟨D,h,l T tr _ (extend m h) e⟩

end IU13B1.Digit
