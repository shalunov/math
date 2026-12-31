import Inverse.Separation
import CohenInternal.Pull
import LeastPredecessor.Internal.Bridge
open LeastPredecessor.Internal
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {J L : Real M → M.obj} {G₀ D₀ H : M.obj}

theorem inFiber.upper (u : inFiber J X (join P R) T Y) (p : TLe P X) :
    degree (join Y R) = degree T := by
  refine Eq.trans ((degree_eq _ _).mpr ⟨?_,?_⟩) u.2.2
  · exact join_le (join_l _ _) ((join_r _ _).trans (join_r _ _))
  exact join_le (join_l _ _) (join_le ((p.trans u.1).trans (join_l _ _)) (join_r _ _))

theorem blocked.bad (a : blocked C T Y) (b : degree B = degree C)
    (g : degree (join B G) = degree Y) (aY : TLe Y T) : bad B G T := by
  obtain ⟨u,⟨l,w,m,h⟩,n⟩ := blocked_iff.mp a
  have t := ((degree_eq _ _).mp b).1.trans l
  have d := join_le t (TLe.refl u)
  obtain ⟨s,v⟩ := (degree_eq _ _).mp h
  obtain ⟨x,y⟩ := (degree_eq _ _).mp g
  have c : TLe G (join (join B u) w) :=
    (join_r B G).trans (x.trans
      (aY.trans (v.trans (join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _)))))
  exact ⟨u,w,(join_l _ _).trans s,(join_r _ _).trans s,random_down d m,c,
    fun r => n (y.trans (join_le t (r.trans d)))⟩

/-- Any competing predecessor at the actual degree forces a non-null
exception in the ordinary fresh section, for each witnessing presentation.
This conclusion is independent of the choice of representative R. -/
theorem positive_fresh_failure (q : weakUpper J P Y) (p : TLe P X)
    (u : inFiber J X (join P R) T Y) (a : blocked C T Y) (b : degree B = degree C)
    (g : degree (join B G) = degree Y) :
    ∃ k, ¬Thin (fun r => bad B G (join (join B G) r)) k := by
  apply Classical.byContradiction
  intro n
  have y := ((degree_eq _ _).mp g).1
  have z := ((degree_eq _ _).mp g).2
  have e : AE (fun r => ¬badDegree B G (degree (join Y r))) := by
    intro k
    have c : Thin (fun r => bad B G (join (join B G) r)) k :=
      not_not.mp fun t => n ⟨k,t⟩
    apply c.sub
    intro r t
    exact (badDegree_iff.mp (not_not.mp t)).up
      (join_le (z.trans (join_l _ _)) (join_r _ _))
  apply avoid_bad_upper q (p.trans u.1) u.2.1
    (badDegree_sigmaFour ((join_l _ _).trans y) ((join_r _ _).trans y)) e
  exact ⟨T,(u.upper p).symm,a.bad b g ((join_l _ _).trans ((degree_eq _ _).mp u.2.2).1)⟩

end Inverse
