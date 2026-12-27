import IU11121FieldProduct
/-! Increasing covers indexed by all of the model's omega. Expressions
used in Separation are guarded graph formulas even for nonstandard models. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

def Covers (V : ZFCModel.{0}) (c a p : V.obj) :=
  V.Map p V.omega c ∧ Inc V.toSets p ∧
    ∀ r, V.mem r a → ∃ n, V.mem n V.omega ∧ V.mem r (V.app p n)

def Exceeds (V : ZFCModel.{0}) (f p q : V.obj) :=
  ∃ n, V.mem n V.omega ∧ V.mem q (V.app f (V.app p n))

def Above (V : ZFCModel.{0}) (c f a q : V.obj) :=
  ∀ p, Covers V c a p → Exceeds V f p q

def OuterLow (V : ZFCModel.{0}) (c f a q : V.obj) :=
  PosRat V.toSets q ∧ ∃ r, PosRat V.toSets r ∧ RatLT V.toSets q r ∧ Above V c f a r

def Outer (V : ZFCModel.{0}) (c f a t : V.obj) :=
  ∀ q, V.mem q t ↔ OuterLow V c f a q

def Chain (V : ZFCModel.{0}) (p : V.obj) :=
  ∀ n a b, V.mem n V.omega → V.atPair p n a → V.atPair p (V.succ n) b → V.sub a b

def Hits (V : ZFCModel.{0}) (a p : V.obj) :=
  ∀ r, V.mem r a → ∃ n t, V.mem n V.omega ∧ V.atPair p n t ∧ V.mem r t

def Greater (V : ZFCModel.{0}) (f p q : V.obj) :=
  ∃ n t z, V.mem n V.omega ∧ V.atPair p n t ∧ V.atPair f t z ∧ V.mem q z

def Strong (V : ZFCModel.{0}) (c f a q : V.obj) :=
  ∀ p, V.Map p V.omega c → Chain V p → Hits V a p → Greater V f p q

theorem chain_iff (m : V.Map p V.omega c) : Chain V p ↔ Inc V.toSets p := by
  refine ⟨fun h n hn => h _ _ _ hn (m.2 _ hn).2 (m.2 _ (V.laws.infinity.1.2 _ hn)).2,?_⟩
  intro h n a b hn e g
  rw [← map_at m e,← map_at m g]
  exact h n hn

theorem hits_iff (m : V.Map p V.omega c) :
    Hits V a p ↔ ∀ r, V.mem r a → ∃ n, V.mem n V.omega ∧ V.mem r (V.app p n) := by
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨n,t,hn,atp,rt⟩
    exact ⟨n,hn,(map_at m atp).symm ▸ rt⟩
  · rintro ⟨n,hn,rn⟩
    exact ⟨n,_,hn,(m.2 _ hn).2,rn⟩

theorem greater_iff (mf : V.Map f c t) (m : V.Map p V.omega c) :
    Greater V f p q ↔ Exceeds V f p q := by
  constructor
  · rintro ⟨n,a,b,hn,pa,fb,qb⟩
    exact ⟨n,hn,by rwa [map_at m pa,map_at mf fb]⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨n,_,_,hn,(m.2 _ hn).2,(mf.2 _ (m.2 _ hn).1).2,h⟩

theorem strong_iff (mf : V.Map f c t) : Strong V c f a q ↔ Above V c f a q := by
  constructor
  · rintro h p ⟨m,inc,hits⟩
    exact (greater_iff (V := V) mf m).mp (h p m ((chain_iff (V := V) m).mpr inc)
      ((hits_iff (V := V) m).mpr hits))
  · intro h p m cp hits
    exact (greater_iff (V := V) mf m).mpr (h p ⟨m,(chain_iff (V := V) m).mp cp,
      (hits_iff (V := V) m).mp hits⟩)

theorem dStrong (V : ZFCModel.{0}) (c f a q : Nat) :
    V.D (fun z => Strong V (z c) (z f) (z a) (z q)) := by
  unfold Strong Chain Hits Greater
  apply D.every
  apply D.imp (Extension.liftgraph (Extension.tIndex V 0) (Extension.tOmega V) (Extension.tIndex V (c+1)))
  treeCode V

theorem dRat (V : ZFCModel.{0}) (q : Nat) : V.D (fun s => PosRat V.toSets (s q)) := by
  unfold PosRat Ratio
  treeCode V <;> exact 0

theorem dLt (V : ZFCModel.{0}) (q r : Nat) : V.D (fun s => RatLT V.toSets (s q) (s r)) := by
  unfold RatLT Ratio
  cellCode V <;> exact 0

def RawOuter (V : ZFCModel.{0}) (c f a t : V.obj) :=
  ∀ q, V.mem q t ↔ PosRat V.toSets q ∧
    ∃ r, PosRat V.toSets r ∧ RatLT V.toSets q r ∧ Strong V c f a r

theorem dRawOuter (V : ZFCModel.{0}) (c f a t : Nat) :
    V.D (fun z => RawOuter V (z c) (z f) (z a) (z t)) := by
  unfold RawOuter
  repeat' first | apply dStrong | apply dRat | apply dLt | apply D.atom | apply D.every |
    apply D.iff | apply D.both | apply D.some

theorem raw_outer_iff (mf : V.Map f c t) : RawOuter V c f a e ↔ Outer V c f a e :=
  forall_congr' fun _ => iff_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (strong_iff (V := V) mf))))

end
end IU11121.ProductSpace

