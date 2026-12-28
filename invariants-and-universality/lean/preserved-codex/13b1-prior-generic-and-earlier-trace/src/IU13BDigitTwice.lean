import IU13BDigitDiagonal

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

def Page (M : ZFCModel.{0}) (o C E D d R b : M.obj) :=
  ∃ j, Table M o C d R j ∧ Echoes M C E D b j

theorem upPage (M : ZFCModel.{0}) (o C E D d R b : Nat) :
    Up M (fun s => Page M (s o) (s C) (s E) (s D) (s d) (s R) (s b)) := by
  unfold Page
  apply Up.some
  exact (upTable M (o+1) (C+1) (d+1) (R+1) 0).both
    (upEchoes M (C+1) (E+1) (D+1) (b+1) 0)

def Twice (M : ZFCModel.{0}) (C E D b t w : M.obj) :=
  ∃ o A d R S, Ticks M o ∧ M.Map d o A ∧ Chart M w R ∧ Diagonal M o S ∧
    Page M o C E D d R b ∧ Page M o C E D d S t

theorem upTwice (M : ZFCModel.{0}) (C E D b t w : Nat) :
    Up M (fun s => Twice M (s C) (s E) (s D) (s b) (s t) (s w)) := by
  unfold Twice
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.some
  exact (upTicks M 4).both ((upMap M 2 4 3).both ((upChart M (w+5) 1).both
    ((upDiagonal M 4 0).both ((upPage M 4 (C+5) (E+5) (D+5) 2 1 (b+5)).both
      (upPage M 4 (C+5) (E+5) (D+5) 2 0 (t+5))))))

def Lines (M : ZFCModel.{0}) (π v d : M.obj) (G : Set M.obj) (ι : Inclusion M N) (b : N.obj) :=
  real N b ∧ ∀ i, M.mem i M.omega → (N.mem (ι.j i) b ↔ Scan M π v (Stream M d G) i)

theorem Page.read (a : Binary M π v R) (p : Page M M.omega C E D d R b)
    (m : M.Map d M.omega A) (l : Induced M T C E G) (k : Visible ι I G)
    (nz : G.Nonempty) (o' : Ordered M C E) (s : M.sub D T) :
    Lines M π v d G ι (interpret N I (ι.j b)) := by
  obtain ⟨j,h,c⟩ := p
  obtain ⟨q,hq⟩ := nz
  rw [c.value (l.localize o' s) k hq]
  exact Motion.read_matrix k hq l m ((table_iff a).mp h)

end IU13B1.Digit
