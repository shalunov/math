import MartinLR.Recovery.FiniteProjection
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}} {F : Real M → M.obj}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600

open FirstJump Signed Hidden


/-- Direct test-name interface. The upper oracle and programs can depend on
the selected mark. -/
theorem finite_projection_tests (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (growth : OnCone (Raises F)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m v w U W, MarkAt (Blocks LexLE o.Lex) y m ∧ F y = degree v ∧
        TLe w (join y m) ∧ UniformOpen v U ∧ UniformOpen w W ∧
        (∀ n, OpenAt U n (evenPart m)) ∧
        (∀ n k, Thin (fun z => OpenAt U n z ∧ ¬OpenAt W n z) k) ∧ Budget W)) :
    OnCone (Minima.Internal.At F (fun y v => TLe (IU8114.jump y) v)) := by
  apply finite_projection ad dc f growth o
  intro b
  obtain ⟨y,t,m,v,w,U,W,h,l,r,p,q,s,e,g⟩ := c b
  exact ⟨y,t,m,h,mark_witness l r p q s e g⟩

/-- Attach the hidden rows after the test point is chosen. This version
uses the suffix hierarchy's local reduction with left-associated joins. -/
theorem finite_projection_minimum (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (growth : OnCone (Raises F)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ z v w U W, Minima.Internal.RandomMinimum y z ∧ F y = degree v ∧
        (∀ t, MarkAt o.Lex (join y z) t → TLe w (join (join y z) t)) ∧
        UniformOpen v U ∧ UniformOpen w W ∧ (∀ n, OpenAt U n z) ∧
        (∀ n k, Thin (fun r => OpenAt U n r ∧ ¬OpenAt W n r) k) ∧ Budget W)) :
    OnCone (Minima.Internal.At F (fun y v => TLe (IU8114.jump y) v)) := by
  apply finite_projection_tests ad dc f growth o
  intro b
  obtain ⟨y,q,z,v,w,U,W,h,l,r,t,u,s,e,g⟩ := c b
  obtain ⟨a,j⟩ := extend_minimum o h
  refine ⟨y,q,join z a,v,w,U,W,j,l,?_,t,u,by rwa [even_join],e,g⟩
  exact (r a (remaining_mark j)).trans (join_le
    (join_le (join_l ..) ((join_l ..).trans (join_r ..))) ((join_r ..).trans (join_r ..)))

end MartinLR.Recovery
