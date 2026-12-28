import LoomBank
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

/-- An assignment pair fails at one tag. In the hand the threshold
is the end of the offered stem, irrespective of the rate witness j. -/
def Fault (V : ZFCModel.{0}) (o c f s H x y j n : V.obj) :=
  ∃ i k u v z, V.mem i o ∧ V.mem k o ∧ V.mem u c ∧ V.mem v c ∧
    z = tag V i k u v ∧ V.atPair f z n ∧ MatchesWord V x u k ∧
    (¬ V.mem i j ∨ (V.mem x H ∧ ¬Active V o c s i x)) ∧ ¬MatchesWord V y v i

theorem fault_def (V : ZFCModel.{0}) (o c f s H x y j n : Nat) :
    V.D (fun a => Fault V (a o) (a c) (a f) (a s) (a H) (a x) (a y) (a j) (a n)) := by
  unfold Fault Active MatchesWord
  repeat first | apply dTag | apply dOut | apply D.atom | apply D.atPair | apply D.both |
    apply D.either | apply D.neg | apply D.iff | apply D.imp | apply D.some | apply D.every

def Pass (V : ZFCModel.{0}) (o c f s H x y t : V.obj) :=
  ∃ j, V.mem j o ∧ ¬∃ n, V.mem n t ∧ Fault V o c f s H x y j n

theorem pass_def (V : ZFCModel.{0}) (o c f s H x y t : Nat) :
    V.D (fun a => Pass V (a o) (a c) (a f) (a s) (a H) (a x) (a y) (a t)) := by
  unfold Pass
  repeat first | apply fault_def | apply D.atom | apply D.both | apply D.neg | apply D.some

theorem pass_iff (w : Captures V f r t) :
    Pass V V.omega (C V) f s H x y t ↔
      (∃ j, V.mem j V.omega ∧ Rate V r x y j) ∧
      (V.mem x H → Tests V V.omega (C V) r s x y) := by
  constructor
  · rintro ⟨j,m,b⟩
    have a (i) (h : V.mem i V.omega) (l : ¬ V.mem i j ∨
        (V.mem x H ∧ ¬Active V V.omega (C V) s i x))
        (v) (p : Out V V.omega (C V) r i x v) : MatchesWord V y v i := by
      obtain ⟨e,k,d,u,g,z,q⟩ := p
      obtain ⟨n,a,c⟩ := (w _).mp z
      exact Classical.byContradiction fun y' => b ⟨n,c,i,k,u,v,_,h,d,g,e,rfl,a,q,l,y'⟩
    exact ⟨⟨_,m,fun i h l => a i h (.inl l)⟩,fun d i h l v _ => a i h (.inr ⟨d,l⟩) v⟩
  rintro ⟨⟨j,m,h⟩,q⟩
  refine ⟨_,m,?_⟩
  rintro ⟨n,a,i,k,u,v,_,b,d,c,e,rfl,z,g,l,y'⟩
  have p : Out V V.omega (C V) r i x v := ⟨e,k,d,u,c,(w _).mpr ⟨n,z,a⟩,g⟩
  exact y' (l.elim (fun v₀ => h _ b v₀ _ p) (fun v₀ => q v₀.1 _ b v₀.2 _ e p))

theorem pass_event (V : ZFCModel.{0}) (f s H x y : V.obj) :
    Event V (Pass V V.omega (C V) f s H x y) := by
  let a := push V.omega (push (C V) (push f (push s (push H (push x (V.env y))))))
  obtain ⟨_,w⟩ := V.relate V.omega (C V) a (fun z =>
    ¬∃ n, V.mem n (z 1) ∧ Fault V (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 0) n)
    (by repeat first | apply fault_def | apply D.atom | apply D.both | apply D.neg | apply D.some)
  change V.Rel V.omega (C V) _ (fun j t => ¬∃ n, V.mem n t ∧
    Fault V V.omega (C V) f s H x y j n) at w
  refine event_some w ?_
  intro j _
  exact (event_hit (V := V) (Fault V V.omega (C V) f s H x y j)
    (V.cut V.omega (push j a) (fun z =>
      Fault V (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 1) (z 0))
      (by apply fault_def))).neg

end IU13B2.Dyadic.InternalTree.Loom
