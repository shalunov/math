import LoomCertify
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {θ : Formula}

def Charted (V : ZFCModel.{0}) (φ θ : Formula) (P L o z h a r : V.obj) :=
  ∃ Q D U F N, Quad V r Q D U F ∧ Cut V P a Q ∧ Rise.Restricted V L Q D ∧
    Chosen V φ Q D o z N ∧ Receives V θ Q D z h N U F

theorem charted_def (V : ZFCModel.{0}) (φ θ : Formula) (P L o z h a r : Nat) :
    V.D (fun s => Charted V φ θ (s P) (s L) (s o) (s z) (s h) (s a) (s r)) := by
  have dRestrict (a b c : Nat) : V.D (fun s => Rise.Restricted V (s a) (s b) (s c)) :=
    ⟨_,(restrictF a b c).choose_spec V⟩
  have dCutA (a b c : Nat) : V.D (fun s => Cut V (s a) (s b) (s c)) :=
    ⟨_,(cutF a b c).choose_spec V⟩
  have dReceive (a b c d f g l : Nat) : V.D (fun s =>
      Receives V θ (s a) (s b) (s c) (s d) (s f) (s g) (s l)) :=
    ⟨_,(receiveF θ a b c d f g l).choose_spec V⟩
  have dQuadA (a b c d f : Nat) : V.D (fun s => Quad V (s a) (s b) (s c) (s d) (s f)) := by
    unfold Quad
    int16410
  unfold Charted
  repeat first | apply dChosen | apply dRestrict | apply dReceive |
    apply dCutA | apply dQuadA | apply D.both | apply D.some

theorem chosen_carrier (M Z : Presentation O) (i : Describes Condition φ)
    (w : Chosen V φ M.carrier M.edges V.omega V.empty N) : CarrierName Z N := by
  intro G g A
  obtain ⟨W⟩ := triple_presentation A
  exact ⟨W,pooled_value M Z g i w W.carrier
    (fun x => (W.valid x).trans (condition A).symm)⟩

theorem charted_at [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (e : Encodes θ Printed) (d : Grid V π) (k : V.obj) (a : V.obj) :
    ∃ r, Charted V φ θ P L V.omega V.empty (key V π k) a r := by
  obtain ⟨Q,c⟩ := cut_exists V P a
  let M := Cross.graph (cut_order sys.iter.orderOn c)
  obtain ⟨N,n⟩ := choose_name M φ
  have b := (M.valid V.empty).mpr (blank_at sys.iter c)
  have i : CarrierName M N := chosen_carrier M M sys.firstCode n
  obtain ⟨U,F,B,w,m,l⟩ := libraries M b d k i
  have r := certify M e (show Sheet M π k N U F from ⟨i,w,⟨B,m⟩,l⟩)
  have q : M.carrier = Q := graph_carrier _
  rw [q] at n r
  exact ⟨_,_,_,_,_,_,⟨_,_,rfl,rfl,rfl⟩,c,fun _ _ => M.edge _ _,n,r⟩

end IU13B2.Dyadic.InternalTree.Loom
