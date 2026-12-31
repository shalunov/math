import MartinLR.Recovery.Identity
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


/-- Common names with null rather than literal inclusion also force
strict growth on a cone under the identity lower bound. -/
theorem finite_projection_above (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (lower : OnCone (Minima.Internal.At F TLe)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness F y m (evenPart m))) :
    OnCone (Minima.Internal.At F (fun y v => TLe (IU8114.jump y) v)) := by
  apply finite_projection ad dc f (strict_cone ad f lower ?_) o c
  intro b
  obtain ⟨y,q,m,h,w⟩ := c b
  exact ⟨y,q,witness_strict h w⟩

/-- Single-row instance of the countable-support comparison with all
test names explicit. No choice of programs uniform across marks. -/
theorem row_zero (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (lower : OnCone (Minima.Internal.At F TLe)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∀ m, MarkAt (Blocks LexLE o.Lex) y m →
        ∃ v w U W, F y = degree v ∧ TLe w (join y m) ∧
          UniformOpen v U ∧ UniformOpen w W ∧ (∀ n, OpenAt U n (evenPart m)) ∧
          (∀ n k, Thin (fun z => OpenAt U n z ∧ ¬OpenAt W n z) k) ∧ Budget W)) :
    OnCone (Minima.Internal.At F (fun y v => TLe (IU8114.jump y) v)) := by
  apply finite_projection_above ad dc f lower o
  intro b
  obtain ⟨y,p,t⟩ := c b
  obtain ⟨z,q⟩ := Minima.Internal.exists_randomMinimum y
  obtain ⟨h,v⟩ := extend_minimum o q
  obtain ⟨_,_,_,_,l,r,s,e,u,w,g⟩ := t _ v
  exact ⟨y,p,_,v,mark_witness l r s e u w g⟩

end MartinLR.Recovery
