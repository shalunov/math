import LoomPin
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

open Fragment
def Tick (V : ZFCModel.{0}) (P Q N w a b : V.obj) :=
  ∃ n m p q s, a = V.ordered n p ∧ V.atPair w n s ∧ m = V.succ n ∧
    b = V.ordered m q ∧ V.sub p q ∧ Pin V P Q N s q

def TickOps (V : ZFCModel.{0}) (U : V.obj) :=
  (∀ K P Q N w, V.mem K U → V.mem P U → V.mem Q U → V.mem N U → V.mem w U →
    ∃ R, V.mem R U ∧ V.Rel K K R (Tick V P Q N w)) ∧
  (∀ P v, V.mem P U → V.mem v U →
    ∃ R, V.mem R U ∧ V.Rel V.omega P R (fun n a => ∃ b, V.atPair v n b ∧ b = V.ordered n a))

theorem regular_tick (h : Universe V k d H) (ω : V.mem V.omega H) : TickOps V H := by
  constructor
  · intro K P Q N w j _ _ _ _
    obtain ⟨_,t⟩ := V.cartesian K K
    obtain ⟨_,r⟩ := V.relate K K (push P (push Q (push N (V.env w))))
      (fun s => Tick V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
      (by unfold Tick Pin StemAt Support Has FirstTrace.Clash FirstTrace.Witness; sets16410)
    exact ⟨_,h.subset (small_product h j j t) (fun _ i => (t _).mpr (r.1 _ i)),r⟩
  intro P v j _
  obtain ⟨_,t⟩ := V.cartesian V.omega P
  obtain ⟨_,r⟩ := V.relate V.omega P (V.env v)
    (fun s => ∃ b, V.atPair (s 2) (s 0) b ∧ b = V.ordered (s 0) (s 1)) (by int16410)
  exact ⟨_,h.subset (small_product h ω j t) (fun _ i => (t _).mpr (r.1 _ i)),r⟩

theorem tick_rule (o : Basis V U) (c : TickOps V U) (r : FirstTrace.Roster V U X P)
    (q₀ : Portion V U W.Q Q) (q : V.mem Q U) (n : V.mem N U) (l : V.mem w U)
    (hw : V.Map w V.omega S) (t : V.mem K U) (k₀ : V.Product V.omega P K) :
    ∃ u, V.mem u U ∧ V.Map u K K ∧ ∀ z, V.mem z K → Tick V P Q N w z (V.app u z) := by
  obtain ⟨R,h,e⟩ := c.1 _ _ _ _ _ t r.order q n l
  obtain ⟨u,j,m,b⟩ := o.choice t h (by
    intro z hz
    obtain ⟨i,p,hi,hp,rfl⟩ := (k₀ z).mp hz
    obtain ⟨a,g,y,x⟩ := pin_dense r q₀ N (V.app w i) hp
    have y₀ := (k₀ _).mpr ⟨_,_,V.laws.infinity.1.2 _ hi,g,rfl⟩
    exact ⟨_,y₀,(e.2 _ _ hz y₀).mpr ⟨i,_,p,a,_,rfl,(hw.2 _ hi).2,rfl,rfl,y,x⟩⟩)
  exact ⟨u,j,m,fun i a => (e.2 _ _ a (m.2 _ a).1).mp (b i a)⟩

end IU13B2.Dyadic.InternalTree.Loom
