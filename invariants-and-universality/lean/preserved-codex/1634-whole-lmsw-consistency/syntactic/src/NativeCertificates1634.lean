import FirstQuotients1634
import GroundTransitiveCover16410

/-! Internalize the bisimulation certificates for an arbitrary coded
order, including the actual locked order and both product orders. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {X : Type} {C : V.Ctx X}
  {p q x y z : X → V.obj}

def Internal3 (V : ZFCModel.{0}) (R : V.obj → V.obj → V.obj → Prop) :=
  ∀ {X : Type} {C : V.Ctx X} {p x y : X → V.obj}, DF C p → DF C x → DF C y →
    DP C (fun t => R (p t) (x t) (y t))

theorem validDP (c : Coded V P) (a : DF C p) : DP C (fun t => P.valid (p t)) := by
  obtain ⟨A,_,h,_⟩ := c
  exact (DP.mem a (DF.const _ A)).congr fun _ => h _

theorem refinesDP (c : Coded V P) (a : DF C p) (b : DF C q) :
    DP C (fun t => Refines P (p t) (q t)) := by
  obtain ⟨A,L,h,l⟩ := c
  have r := (DP.mem a (DF.const _ A)).both ((DP.mem b (DF.const _ A)).both
    (DP.atPair (DF.const _ L) a b))
  exact r.congr fun t =>
    ⟨fun ⟨e,f,g⟩ => ⟨(h _).mp e,(h _).mp f,(l.2 _ _ e f).mp g⟩,
      fun ⟨e,f,g⟩ => ⟨(h _).mpr e,(h _).mpr f,
        (l.2 _ _ ((h _).mpr e) ((h _).mpr f)).mpr g⟩⟩

theorem entryDP (c : Coded V P) : Internal3 V (Entry P) := by
  intro X C p a x i j k
  apply DP.some
  exact (refinesDP c i.up (DF.here _)).both (DP.atPair k.up j.up (DF.here _))

theorem triplesDP (c : Coded V P) (d : DF C z) (i : DF C p) (j : DF C x) (k : DF C y) :
    DP C (fun t => Triples P (z t) (p t) (x t) (y t)) :=
  (validDP c i).both (DP.atPair d i (j.ordered k))

theorem forwardDP (c : Coded V P) (d : DF C z) (i : DF C p) (j : DF C x) (k : DF C y) :
    DP C (fun t => Forward P (Triples P (z t)) (p t) (x t) (y t)) := by
  apply DP.every
  apply DP.every
  apply DP.imp (refinesDP c (DF.here _).up i.up.up)
  apply DP.imp (entryDP c (DF.here _).up (DF.here _) j.up.up)
  apply DP.some
  apply DP.some
  exact (refinesDP c (DF.here _).up (DF.here _).up.up.up).both
    ((entryDP c (DF.here _).up (DF.here _) k.up.up.up.up).both
      (triplesDP c d.up.up.up.up (DF.here _).up (DF.here _).up.up (DF.here _)))

theorem certificateDP (c : Coded V P) (d : DF C z) :
    DP C (fun t => Certificate P (z t)) := by
  apply DP.every
  apply DP.every
  apply DP.every
  apply DP.imp (triplesDP c d.up.up.up (DF.here _).up.up (DF.here _).up (DF.here _))
  exact (forwardDP c d.up.up.up (DF.here _).up.up (DF.here _).up (DF.here _)).both
    (forwardDP c d.up.up.up (DF.here _).up.up (DF.here _) (DF.here _).up)

/-- A single internal certificate suffices, even if the derivation of
Matches used symmetry and finitely many intermediate names. -/
def Linked (P : Poset V) (p x y : V.obj) :=
  ∃ q d, Refines P p q ∧ Certificate P d ∧ Triples P d q x y

theorem linkDP (c : Coded V P) : Internal3 V (Linked P) := by
  intro X C p x y i j k
  apply DP.some
  apply DP.some
  exact (refinesDP c i.up.up (DF.here _).up).both
    ((certificateDP c (DF.here _)).both
      (triplesDP c (DF.here _) (DF.here _).up j.up.up k.up.up))

theorem child {D p x a : V.obj} (tr : V.isTrans D) (h : V.mem x D)
    (e : Entry P p a x) : V.mem a D := by
  obtain ⟨_,_,t⟩ := e
  have z := tr _ h _ t
  have w := tr _ z _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact tr _ w _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))

theorem relation_code (c : Coded V P) (D : V.obj) {R : V.obj → V.obj → V.obj → Prop}
    (d : Internal3 V R) :
    ∃ S, ∀ p x y, Triples P S p x y ↔ P.valid p ∧ V.mem x D ∧ V.mem y D ∧ R p x y := by
  obtain ⟨A,_,a,_⟩ := c
  obtain ⟨W,w⟩ := V.cartesian D D
  obtain ⟨Z,z⟩ := V.cartesian A W
  obtain ⟨S,s⟩ := V.defineSet Z (fun t => ∃ p x y, t = V.ordered p (V.ordered x y) ∧ R p x y)
    (by
      apply DP.some
      apply DP.some
      apply DP.some
      apply DP.both
      · slots1634
      exact d (DF.here _).up.up (DF.here _).up (DF.here _))
  refine ⟨S,fun p x y => ?_⟩
  constructor
  · rintro ⟨hp,h⟩
    obtain ⟨m,_,_,_,e,r⟩ := (s _).mp h
    obtain ⟨rfl,j⟩ := ordered_inj (M:=V) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) j
    obtain ⟨_,_,_,q,k⟩ := (z _).mp m
    obtain ⟨_,rfl⟩ := ordered_inj (M:=V) k
    obtain ⟨_,_,hx,hy,l⟩ := (w _).mp q
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) l
    exact ⟨hp,hx,hy,r⟩
  · rintro ⟨hp,hx,hy,r⟩
    exact ⟨hp,(s _).mpr ⟨(z _).mpr ⟨_,_,(a _).mpr hp,(w _).mpr ⟨_,_,hx,hy,rfl⟩,rfl⟩,
      _,_,_,rfl,r⟩⟩

theorem coinduct (c : Coded V P) {R : V.obj → V.obj → V.obj → Prop} (d : Internal3 V R)
    (step : ∀ p x y, P.valid p → R p x y → Forward P R p x y ∧ Forward P R p y x)
    {p x y : V.obj} (hp : P.valid p) (r : R p x y) : Linked P p x y := by
  obtain ⟨D,tr,m⟩ := IU16410.CohenRealization.ground_transitive_cover V (V.pair x y)
  obtain ⟨S,s⟩ := relation_code c D d
  have f {q a b} (ha : V.mem a D) (hb : V.mem b D) (h : Forward P R q a b) :
      Forward P (Triples P S) q a b := by
    intro t u l e
    obtain ⟨w,v,le,k,hv⟩ := h _ _ l e
    exact ⟨_,_,le,k,(s _ _ _).mpr ⟨le.1,child tr ha e,child tr hb k,hv⟩⟩
  refine ⟨p,S,self hp,?_,(s _ _ _).mpr ⟨hp,tr _ m _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    tr _ m _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)),r⟩⟩
  intro q a b h
  obtain ⟨hq,ha,hb,u⟩ := (s _ _ _).mp h
  exact ⟨f ha hb (step _ _ _ hq u).1,f hb ha (step _ _ _ hq u).2⟩

end IU1634.Native
