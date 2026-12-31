import Directed.FiniteEnumeration
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Labels
open RR.Internal.Consumer MaskRead
variable {D₀ : Real M → Prop} {Φ : Real M → Real M}
set_option maxHeartbeats 1900000
set_option maxRecDepth 4500

/-- Arbitrary internal map on the degree space, with unordered
finite degree sets as values. No enumeration of its values is given
as a function of the input. -/
def MapsFiniteDegrees (M : Model.{u}) (H : M.obj) :=
  ∀ x : Real M, ∃ I, finiteDegrees M I ∧ ∀ z, M.atPair H (degree x) z ↔ z = I

theorem pull_family (ad : AD M) (v : MapsFiniteDegrees M H) : Family (pull M H) := by
  refine ⟨?_,?_,fun _ _ e => congrArg (IU823FO.read M H) e⟩
  · obtain ⟨s,p⟩ := replace (M.power M.omega)
      ((V.root M).ord ((V.const H).rd (V.degree (RV.view (V.root M)))))
    refine ⟨s,fun z => (p _).trans ⟨?_,?_⟩⟩
    · rintro ⟨a,i,rfl⟩
      let r : Real M := ⟨a,(M.power_spec _ _).mp i⟩
      refine ⟨r,?_⟩
      change M.ordered r.v (pull M H (view M r.v)) = _
      rw [view_eq]
    rintro ⟨x,rfl⟩
    exact ⟨x.v,(M.power_spec _ _).mpr x.sub,by rw [view_eq];rfl⟩
  intro x
  obtain ⟨I,a,k⟩ := v x
  rw [show pull M H x = I from pick_spec ((k _).mpr rfl) (fun z => (k z).mp)]
  exact a.presentation ad

theorem finite_graph_iff (ad : AD M) (J : Real M → M.obj) :
    Family J ↔ ∃ H, MapsFiniteDegrees M H ∧ pull M H = J := by
  constructor
  · intro f
    let v := RV.view (V.root M)
    obtain ⟨H,p⟩ := replace (M.power M.omega) ((V.degree v).ord (f.1.graph v))
    have k (x : Real M) (z : M.obj) : M.atPair H (degree x) z ↔ z = J x := by
      rw [Sets.atPair,p]
      constructor
      · rintro ⟨a,_,e⟩
        obtain ⟨l,r⟩ := op_inj (M:=M) e
        exact r.trans (f.2.2 _ _ l.symm)
      rintro rfl
      exact ⟨x.v,(M.power_spec _ _).mpr x.sub,by rw [view_eq]⟩
    refine ⟨H,fun x => ?_,funext fun x => pick_spec ((k x _).mpr rfl) (fun z => (k x z).mp)⟩
    obtain ⟨_,_,l⟩ := f.2.1 x
    exact ⟨_,l.finite,k x⟩
  rintro ⟨H,h,rfl⟩
  exact pull_family ad h

/-- Finite-valued random-slice rigidity on the internal graph itself. -/
theorem finite_slice_graph (ad : AD M) (g : MapsFiniteDegrees M H) (B : Real M) :
    ∃ K, finiteDegrees M K ∧
      AE (fun x => let I := IU823FO.read M H (degree (join B x))
        (∀ d, M.mem d K → M.mem d I) ∧
        ∀ y, M.mem (degree y) I → ¬M.mem (degree y) K → TLe (join B x) y) := by
  obtain ⟨K,⟨_,_,r⟩,_,v⟩ := finite_output ad (pull_family ad g) B
  exact ⟨K,r.finite,v⟩

end Labels

end Directed
