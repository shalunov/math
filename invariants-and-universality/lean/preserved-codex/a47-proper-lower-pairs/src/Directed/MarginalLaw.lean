import Directed.Raised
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


variable {E : Real M → Prop}

def Saturated (E : Real M → Prop) := ∀ X Y, degree X = degree Y → E X → E Y
def extensionLaw (V : Real M) (E : Real M → Prop) := AE (fun Y => E (join V Y))

theorem extension_twice (ad : AD M) (u : Region M E) (v : Saturated E)
    (w : extensionLaw V E) : AE (fun Y => extensionLaw (join V Y) E) := by
  have c : Region M (fun Z => E (join V Z)) := fun z => u ((RV.const V).join z)
  exact (fubini_out false ad c w).mono fun Y h => h.mono fun Z p =>
    v _ _ (associated V Y Z).symm p

theorem Marginal.extension {Y : Real M → Real M} (m : Marginal k Y) (v : Saturated E)
    (w : extensionLaw V E) (b : TLe B V) :
    AE (fun Z => E (join V (join B (Y Z)))) := by
  apply (m.1.both (m.pull w)).mono
  rintro Z ⟨e,p⟩
  have t : degree (join V (join B (Y Z))) = degree (join V (Y Z)) :=
    (degree_eq _ _).mpr ⟨join_le (join_l _ _) (join_le (b.trans (join_l _ _)) (join_r _ _)),
      join_le (join_l _ _) ((join_r _ _).trans (join_r _ _))⟩
  exact v _ _ (t.trans (join_congr V e)).symm p

theorem Marginal.label {Y : Real M → Real M} (m : Marginal k Y) (g : DegreeMap J)
    (w : StableLabel J V) (b : TLe B V) :
    AE (fun Z => J (join V (join B (Y Z))) = J V) :=
  m.extension (fun x y e u => (g.2.2 x y e).symm.trans u) w b

theorem Marginal.base {Y : Real M → Real M} (m : Marginal k Y) (g : DegreeMap J)
    (w : StableLabel J B) : AE (fun Z => J (join B (Y Z)) = J B) := by
  apply (m.1.both (m.pull w)).mono
  exact fun _ p => (g.2.2 _ _ (join_congr B p.1)).trans p.2

end Directed
