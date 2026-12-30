import B2HighAssignments
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {κ δ i j n m J E G d e w z : V.obj}

theorem markedFrame.ticket {s : SharpTruthFrame V X B} (m : markedFrame V s) :
    sharpEMTicketFrame V B X s.C s.E s.S := by
  obtain ⟨⟨P,p⟩,a⟩ := m
  exact ⟨s,P,p,a,rfl,rfl,rfl⟩

def highHorizontal (V : ZFCModel.{0}) (w B X J i : V.obj) :=
  ∀ C E S, sharpEMTicketFrame V B X C E S → ∀ c, V.mem c C →
    ∀ n, V.mem n w → ∀ f g, highTuple V J i n f → highTuple V J i n g →
      ∀ a b, V.mem a E → V.mem b E → highAgrees V w i n f g a b →
        (V.atPair S c a ↔ V.atPair S c b)

theorem highHorizontal.form (w B X J i : Nat) :
    sharpEMUniform (fun V s => highHorizontal V (s w) (s B) (s X) (s J) (s i)) := by
  unfold highHorizontal
  repeat first
    | apply sharpEMUniform.uni_em_ticket_frame_def
    | apply highTuple.form
    | apply highAgrees.form
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.iff
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.every

theorem highHorizontal.read :
    highHorizontal V V.omega B X J i ↔ tailAgreement V B X J i := by
  constructor
  · intro p s z c cc n nw f g u v a b am bm e
    exact p _ _ _ z.ticket _ cc _ nw _ _ (highTuple.read.mpr u) (highTuple.read.mpr v) _ _
      ((z.2 _).mpr am) ((z.2 _).mpr bm) ((highAgrees.read u.1 v.1 am bm).mpr e)
  intro p C E S fr c cc n nw f g u v a b ae be e
  obtain ⟨s,P,q,z,rfl,rfl,rfl⟩ := fr
  have a₁ := (z a).mp ae
  have b₁ := (z b).mp be
  exact p s ⟨⟨_,q⟩,z⟩ _ cc _ nw _ _ (highTuple.read.mp u) (highTuple.read.mp v) _ _ a₁ b₁
    ((highAgrees.read u.1 v.1 a₁ b₁).mp e)

end IU13B2.Dyadic.InternalTree.Loom
