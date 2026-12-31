import MartinLR.Transcript
import MartinLR.Triangle
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Replay
open Classical Computes Hyp
open FirstJump.Internal (AboveJump Shared Cofinal cone_cofinal)
open Signed Distribution
open FirstJump.Coding.Internal (Majorant clock v)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Minima.Internal (RandomMinimum)
universe u
variable {M : Model.{u}} {w x y z r s t m P K : Real M} {i j k l d n e g : N M}
variable {Γ : Type u} {A : Ctx M Γ} {X Y Z : Γ → Real M} {I J : Γ → N M}
variable {F : Real M → M.obj} {f h : Fn M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
/-- The capture branch on a single fixed hierarchy reduces to the actual
two-test projection theorem, with the order on the tail held fixed. -/
theorem captured_jump (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (g : OnCone (Raises F)) (k : Full K) (c : Cofinal (FixedCapture (Upper K) F)) :
    OnCone (AboveJump F) :=
  Recovery.finite_projection ad dc f g (suffixOrder k)
    (often_map c fun _ h => captured_projection k h)

theorem prefixed (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt HYP F)) (n : ¬ OnCone (AboveJump F)) :
    ∃ K, ∃ k : Full K, OnCone (BoundedAt (Upper K) F) ∧ OnCone (fun x => ¬AboveJump F x) ∧
      OrderedBranch F (first_full k) := by
  obtain ⟨K,k,h⟩ := fixed_hyp ad f b
  have v : OnCone (BoundedAt (Upper (onePlus K)) F) := by
    apply cone_map h
    rintro x ⟨A,B,e,z,q⟩
    exact ⟨A,B,e,z.prepend k,q⟩
  obtain ⟨a,c|⟨p,s⟩⟩ := fixed_reduction ad dc f g (cone_cofinal v) n
  · exact False.elim (n (captured_jump ad dc f g (first_full k) c))
  exact ⟨K,k,h,a,ordered_branch ad dc f (strict_above g) p (first_full k)
    (often_map s fun _ => stream_order)⟩

end MartinLR.Replay
