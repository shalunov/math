import IU13BDigitEquality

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

def Rule (M : ZFCModel.{0}) (C E D b w : M.obj) :=
  ∃ o A d R j, Ticks M o ∧ M.Map d o A ∧ Chart M w R ∧ Table M o C d R j ∧ Echoes M C E D b j

theorem upRule (M : ZFCModel.{0}) (C E D b w : Nat) :
    Up M (fun s => Rule M (s C) (s E) (s D) (s b) (s w)) := by
  unfold Rule
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.some
  exact (upTicks M 4).both ((upMap M 2 4 3).both ((upChart M (w+5) 1).both
    ((upTable M 4 (C+5) 2 1 0).both (upEchoes M (C+5) (E+5) (D+5) (b+5) 0))))

def Original (M : ZFCModel.{0}) (π v w : M.obj) := ∃ R, Chart M w R ∧ Binary M π v R

theorem Rule.read (orig : Original M π v w) (a : Rule M C E D b w) :
    ∃ A d j, M.Map d M.omega A ∧ Motion.Matrix M C d π v j ∧ Echoes M C E D b j := by
  obtain ⟨o,A,d,S,j,to₀,m,c,t,e⟩ := a
  obtain rfl := only to₀
  obtain ⟨R,l,h⟩ := orig
  exact ⟨A,d,j,m,(table_iff (l.transfer c h)).mp t,e⟩

theorem Rule.real (orig : Original M π v w) (a : Rule M C E D b w)
    (o' : Ordered M C E) (s : M.sub D T) :
    ∃ A d, M.Map d M.omega A ∧
      ∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I Z, Induced M T C E Z → Visible ι I Z →
        Z.Nonempty → real N (interpret N I (ι.j b)) ∧
          ∀ i, M.mem i M.omega → (N.mem (ι.j i) (interpret N I (ι.j b)) ↔
            Scan M π v (Stream M d Z) i) := by
  obtain ⟨A,d,j,m,t,e⟩ := a.read orig
  refine ⟨A,d,m,?_⟩
  rintro N ι I Z l vis ⟨p,hp⟩
  rw [e.value (l.localize o' s) vis hp]
  exact Motion.read_matrix vis hp l m t

end IU13B1.Digit
