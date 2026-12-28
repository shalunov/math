import IU13BShortStage
import IU13BSafetyFirst

namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection Rank
variable {M : ZFCModel.{0}} {F d k r x y a b n s t p q z u v i j W : M.obj}
variable {B A S α h P I D H Q R T V C : M.obj}
set_option maxHeartbeats 1500000

def NoLift (M : ZFCModel.{0}) (I A : M.obj) :=
  ∀ Y L R p H U V μ, M.mem p Y → Safety.Decides M Y μ →
    Safety.Lifts M Y L R p H U V I A μ → ¬Safety.Projects M Y L R p H U V I A

theorem no_lift (n : ¬determined M I A) : NoLift M I A :=
  fun _ _ _ _ _ _ _ _ hp d a x => n (Safety.projection hp d a x)

def BadRow (M : ZFCModel.{0}) (B S h k A D : M.obj) :=
  ∃ β, M.mem β S ∧ ¬((∃ i, FitsStage M M.omega B h k A β i) ∧
    ∃ j, FitsStage M M.omega B h k D β j)

def BadGames (M : ZFCModel.{0}) (F d k I A D Q H : M.obj) :=
  SigmaTwo M A ∧ SigmaTwo M D ∧
    ∃ r t, real M r ∧ real M t ∧ Outcomes M F d k r t Q ∧ Outcomes M F d k t r H ∧
     ((¬determined M I A ∧ Counterplays M F d k r t ∧ NoLift M I A) ∨
      (¬determined M I D ∧ Counterplays M F d k t r ∧ NoLift M I D))

/-- One common bank. One of its rows fails to encode the two
signs, or both codings freeze and an actual game admits no
homogeneous projection of the given kind. -/
theorem row_or_game (w : words M F) (m : M.Map d F M.omega)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (p : M.Product (M.power M.omega) (M.power M.omega) P)
    (a : M.sub A P) (cd : complement M P A D)
    (q : coded_payoff M P I A Q) (z : coded_payoff M P I D H)
    (fail : ¬determined M I A ∨ ¬determined M I D)
    (bank : Bank13B2.output M M.omegaTwo M.omegaOne M.omega B)
    (cover : ∀ u, real M u → ∃ α, M.mem α M.omegaTwo ∧ Occurs M B α u)
    (s : Stationary M S) (ph : Pairing M h) (N : Numbering M k) :
    BadRow M B S h k A D ∨ BadGames M F d k I A D Q H := by
  apply or_iff_not_imp_left.mpr
  intro good
  have both (β) (y : M.mem β S) : (∃ i, FitsStage M M.omega B h k A β i) ∧
      ∃ j, FitsStage M M.omega B h k D β j :=
    Classical.byContradiction fun n => good ⟨β,y,n⟩
  obtain ⟨r,hr,g⟩ := freeze_parameter bank cover s ph (fun β y => (both β y).1)
  obtain ⟨t,ht,l⟩ := freeze_parameter bank cover s ph (fun β y => (both β y).2)
  have b : M.sub D P := fun _ j => ((cd _).mp j).1
  have rev := reverse_complement a cd
  exact ⟨(sigma_codes N p).mpr ⟨_,hr,g⟩,(sigma_codes N p).mpr ⟨_,ht,l⟩,
    r,t,hr,ht,outcomes w m wf c p a cd g l q,outcomes w m wf c p b rev l g z,
    fail.imp (fun n => ⟨n,counterplays w m wf c p a cd g l n,no_lift n⟩)
      (fun n => ⟨n,counterplays w m wf c p b rev l g n,no_lift n⟩)⟩

end IU13B.ModelBT.Wadge.Projective
