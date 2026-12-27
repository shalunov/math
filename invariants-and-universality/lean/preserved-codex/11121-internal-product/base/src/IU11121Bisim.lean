import IU11121Presentation
import CohenQuotientUnion16410

/-! Coinduction over an internal set-coded order. A transitive hull
bounds both name arguments. The coinduction relation itself must have
an actual first-order definition in the ground model. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}

open IU16410.CohenRealization.BinaryNames (Row dRow)
variable {p q a b c : V.obj}

def Reads (V : ZFCModel.{0}) (E p a x : V.obj) :=
  ∃ t, V.atPair E p t ∧ V.atPair x a t

def Step (V : ZFCModel.{0}) (E T p a b : V.obj) :=
  ∀ q x, V.atPair E q p → Reads V E q x a →
    ∃ r y, V.atPair E r q ∧ Reads V E r y b ∧ Row V T r x y

def Bisim (V : ZFCModel.{0}) (E p a b : V.obj) :=
  ∃ T, Row V T p a b ∧ ∀ r u v, V.atPair E r r → Row V T r u v →
    Step V E T r u v ∧ Step V E T r v u

theorem dReads (V : ZFCModel.{0}) (E p a x : ℕ) :
    V.D (fun s => Reads V (s E) (s p) (s a) (s x)) := by unfold Reads; int16410

theorem dStep (V : ZFCModel.{0}) (E T p a b : ℕ) :
    V.D (fun s => Step V (s E) (s T) (s p) (s a) (s b)) := by
  unfold Step
  apply D.every
  apply D.every
  apply D.imp (D.atPair V (E+2) 1 (p+2))
  apply D.imp (dReads V (E+2) 1 0 (a+2))
  apply D.some
  apply D.some
  exact (D.atPair V (E+4) 1 3).both ((dReads V (E+4) 1 0 (b+4)).both (dRow V (T+4) 1 2 0))

theorem dBisim (V : ZFCModel.{0}) (E p a b : ℕ) :
    V.D (fun s => Bisim V (s E) (s p) (s a) (s b)) := by
  unfold Bisim
  apply D.some
  apply D.both (dRow V 0 (p+1) (a+1) (b+1))
  apply D.every
  apply D.every
  apply D.every
  exact (D.atPair V (E+4) 2 2).imp ((dRow V 3 2 1 0).imp
    ((dStep V (E+4) 3 2 1 0).both (dStep V (E+4) 3 2 0 1)))

variable (A : Presentation R)
theorem reads_iff : Reads V A.edges p a b ↔ Entry R p a b :=
  exists_congr fun t => and_congr (A.edge _ t) Iff.rfl

theorem diag : V.atPair A.edges p p ↔ R.valid p :=
  (A.edge p p).trans ⟨fun h => h.1,self⟩

theorem step_iff (T : V.obj) :
    Step V A.edges T p a b ↔ Forward R (Triples R T) p a b := by
  unfold Step
  simp only [A.edge,reads_iff A]
  constructor
  · intro h q x l u
    obtain ⟨r,y,rl,v,row⟩ := h q x l u
    exact ⟨r,y,rl,v,rl.1,row⟩
  · intro h q x l u
    obtain ⟨r,y,rl,v,row⟩ := h q x l u
    exact ⟨r,y,rl,v,row.2⟩

theorem witness_iff :
    Bisim V A.edges p a b ↔ ∃ T, Row V T p a b ∧ Certificate R T := by
  unfold Bisim
  simp only [diag A,step_iff A]
  apply exists_congr
  intro T
  apply and_congr_right
  intro _
  exact ⟨fun h q u v r => h q u v r.1 r.2,fun h q u v vq r => h q u v ⟨vq,r⟩⟩

theorem bisim_step (hp : R.valid p) (m : Bisim V A.edges p a b) :
    Forward R (Bisim V A.edges) p a b ∧ Forward R (Bisim V A.edges) p b a := by
  obtain ⟨T,row,h⟩ := (witness_iff A).mp m
  have lift {u v : V.obj} (f : Forward R (Triples R T) p u v) :
      Forward R (Bisim V A.edges) p u v := by
    intro q x l e
    obtain ⟨r,y,d,w,t⟩ := f q x l e
    exact ⟨r,y,d,w,(witness_iff A).mpr ⟨T,t.2,h⟩⟩
  have k := h _ _ _ ⟨hp,row⟩
  exact ⟨lift k.1,lift k.2⟩

/-- A graph on arbitrary names can be restricted to a ground set of
triples. This never requires that an external relation itself be a set
in the ground. -/
theorem coinduct (L : (ℕ → V.obj) → V.obj → V.obj → V.obj → Prop)
    (d : ∀ (ι : ℕ → ℕ) i j k, V.D (fun s => L (fun n => s (ι n)) (s i) (s j) (s k)))
    (e : ℕ → V.obj)
    (step : ∀ t u v, R.valid t → L e t u v →
      Forward R (L e) t u v ∧ Forward R (L e) t v u)
    (hp : R.valid p) (m : L e p a b) : Bisim V A.edges p a b := by
  obtain ⟨D,hD,ha,hb⟩ := two_in (a := a) (b := b)
  obtain ⟨W,hW⟩ := V.cartesian D D
  have d' : V.D (fun s => ∃ x y, s 1 = V.ordered x y ∧ L (fun n => s (n+5)) (s 0) x y) := by
    apply ZFCModel.D.some
    apply ZFCModel.D.some
    exact (ZFCModel.D.orderedEq V 3 1 0).both (d (fun n => n+7) 2 1 0)
  obtain ⟨T,t⟩ := V.relate A.carrier W e
    (fun s => ∃ x y, s 1 = V.ordered x y ∧ L (fun n => s (n+2)) (s 0) x y) d'
  have row (q u v : V.obj) : Row V T q u v ↔ R.valid q ∧ V.mem u D ∧ V.mem v D ∧ L e q u v := by
    constructor
    · intro r
      obtain ⟨p',z,pC,zW,eq⟩ := t.1 _ r
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨x,y,xD,yD,f⟩ := (hW _).mp zW
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) f
      obtain ⟨x,y,g,h⟩ := (t.2 _ _ pC zW).mp r
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) g
      exact ⟨(A.valid _).mp pC,xD,yD,h⟩
    · rintro ⟨vq,du,dv,k⟩
      exact (t.2 q _ ((A.valid _).mpr vq) ((hW _).mpr ⟨u,v,du,dv,rfl⟩)).mpr ⟨u,v,rfl,k⟩
  refine (witness_iff A).mpr ⟨T,(row _ _ _).mpr ⟨hp,ha,hb,m⟩,?_⟩
  intro q u v r
  obtain ⟨hq,du,dv,l⟩ := (row _ _ _).mp r.2
  have lift {x y : V.obj} (dx : V.mem x D) (dy : V.mem y D)
      (f : Forward R (L e) q x y) : Forward R (Triples R T) q x y := by
    intro s w sub z
    obtain ⟨k,i,sk,it,rel⟩ := f _ _ sub z
    exact ⟨k,i,sk,it,sk.1,(row _ _ _).mpr
      ⟨sk.1,trans_child hD dx z,trans_child hD dy it,rel⟩⟩
  have k := step q u v hq l
  exact ⟨lift du dv k.1,lift dv du k.2⟩

end IU11121.Extension

