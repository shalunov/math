import IU11121Native
/-! Intersection of all internal sigma algebras containing the actual
finite cylinders. Equality of values is coded through map graphs, so
no convention for application outside a map's domain is needed. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}

def Space (V : ZFCModel.{0}) (j x : V.obj) := ∀ r, V.mem r x ↔ V.Map r j V.two

def Basic (V : ZFCModel.{0}) (j x e : V.obj) :=
  ∃ u a, FiniteSubset V.toSets u j ∧ V.Map a u V.two ∧ Cylinder V.toSets x u a e

def Algebra (V : ZFCModel.{0}) (j x b : V.obj) :=
  Space V j x ∧ Generated V.toSets x b (Basic V j x)

def Raw (V : ZFCModel.{0}) (j x ω two e : V.obj) :=
  ∃ u a, (V.sub u j ∧ ∃ n, V.mem n ω ∧ V.Equinum u n) ∧ V.Map a u two ∧
    ∀ r, V.mem r e ↔ V.mem r x ∧
      ∀ i, V.mem i u → ∃ z, V.atPair r i z ∧ V.atPair a i z

theorem dRaw (V : ZFCModel.{0}) (j x ω two e : Nat) : V.D (fun z =>
    Raw V (z j) (z x) (z ω) (z two) (z e)) := by
  unfold Raw
  sets16410

theorem raw_iff (sp : Space V j x) : Raw V j x V.omega V.two e ↔ Basic V j x e := by
  unfold Raw Basic
  refine exists_congr fun u => exists_congr fun a => and_congr_right fun h =>
    and_congr_right fun m => forall_congr' fun r => iff_congr Iff.rfl (and_congr_right ?_)
  intro rx
  have mr := (sp r).mp rx
  refine forall_congr' fun i => imp_congr_right fun iu => ?_
  constructor
  · rintro ⟨z,rp,ap⟩
    exact (map_at mr rp).trans (map_at m ap).symm
  · intro eq
    exact ⟨_,(mr.2 i (h.1 _ iu)).2,eq.symm ▸ (m.2 i iu).2⟩

def CodedUnion (V : ZFCModel.{0}) (ω f a : V.obj) :=
  ∀ r, V.mem r a ↔ ∃ n y, V.mem n ω ∧ V.atPair f n y ∧ V.mem r y

theorem union_iff (m : V.Map f V.omega b) :
    CodedUnion V V.omega f a ↔ UnionSeq V.toSets f a := by
  refine forall_congr' fun r => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨l,z,hl,hz,rz⟩
    exact ⟨l,hl,(map_at m hz).symm ▸ rz⟩
  · rintro ⟨l,hl,h⟩
    exact ⟨l,_,hl,(m.2 l hl).2,h⟩

def Closed (V : ZFCModel.{0}) (x ω b : V.obj) :=
  (∀ z, V.mem z b → V.sub z x) ∧ V.mem x b ∧
  (∀ a t c, V.mem a b → V.mem t b → Diff V.toSets a t c → V.mem c b) ∧
  ∀ f a, V.Map f ω b → CodedUnion V ω f a → V.mem a b

theorem dClosed (V : ZFCModel.{0}) (x ω b : Nat) :
    V.D (fun z => Closed V (z x) (z ω) (z b)) := by
  unfold Closed Diff CodedUnion
  sets16410

theorem closed_iff : Closed V x V.omega b ↔ Sigma V.toSets x b := by
  constructor
  · rintro ⟨sub,h,d,u⟩
    exact ⟨fun z hz => (V.laws.power_spec _ _).mpr (sub z hz),h,d,
      fun f a m e => u f a m ((union_iff (V := V) m).mpr e)⟩
  · rintro ⟨sub,h,d,u⟩
    exact ⟨fun z hz => (V.laws.power_spec _ _).mp (sub z hz),h,d,
      fun f a m e => u f a m ((union_iff (V := V) m).mp e)⟩

theorem raw_sub (h : Basic V j x e) : V.sub e x := by
  obtain ⟨_,_,_,_,z⟩ := h
  exact fun r hr => ((z r).mp hr).1

theorem gen (sp : Space V j x) : ∃ b, Algebra V j x b := by
  obtain ⟨B,t⟩ := V.cut (V.power x) (push j (push x (push V.omega (V.env V.two))))
    (fun z => ∀ c, Closed V (z 2) (z 3) c →
      (∀ e, Raw V (z 1) (z 2) (z 3) (z 4) e → V.mem e c) → V.mem (z 0) c) (by
      repeat first | apply dClosed | apply dRaw | apply D.atom | apply D.imp | apply D.every)
  have read (e) : V.mem e B ↔ V.sub e x ∧ ∀ c, Sigma V.toSets x c →
      (∀ a, Basic V j x a → V.mem a c) → V.mem e c := by
    apply (t e).trans
    refine and_congr (V.laws.power_spec _ _) (forall_congr' fun c =>
      imp_congr (closed_iff (V := V)) (imp_congr ?_ Iff.rfl))
    exact forall_congr' fun a => imp_congr (raw_iff sp) Iff.rfl
  refine ⟨B,sp,⟨fun e he => (V.laws.power_spec _ _).mpr ((read _).mp he).1,
    (read _).mpr ⟨fun _ h => h,fun _ h _ => h.2.1⟩,?_,?_⟩,
    fun a h => (read _).mpr ⟨raw_sub h,fun _ _ all => all a h⟩,
    fun c hc all a ha => ((read _).mp ha).2 c hc all⟩
  · intro a d e ha hd diff
    obtain ⟨ax,am⟩ := (read _).mp ha
    have dm := ((read _).mp hd).2
    exact (read _).mpr ⟨fun z hz => ax _ ((diff _).mp hz).1,fun c hc all =>
      hc.2.2.1 _ _ _ (am c hc all) (dm c hc all) diff⟩
  · intro f a m u
    refine (read a).mpr ⟨?_,?_⟩
    · intro z hz
      obtain ⟨n,hn,h⟩ := (u _).mp hz
      exact ((read _).mp (m.2 n hn).1).1 _ h
    · intro c hc all
      exact hc.2.2.2 f a ⟨m.1,fun i hi =>
        ⟨((read _).mp (m.2 i hi).1).2 c hc all,(m.2 i hi).2⟩⟩ u

theorem build (V : ZFCModel.{0}) (j : V.obj) : ∃ x b, Algebra V j x b := by
  obtain ⟨x,hx⟩ := V.map_space j V.two
  exact ⟨x,gen (V := V) hx⟩

theorem build_at (V : ZFCModel.{0}) (k : V.obj) :
    ∃ j x b, ProdSet V.toSets k V.omega j ∧ Algebra V j x b := by
  obtain ⟨j,hj⟩ := V.cartesian k V.omega
  obtain ⟨x,b,hb⟩ := build V j
  exact ⟨j,x,b,hj,hb⟩

end IU11121.ProductSpace
