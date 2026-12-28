import NativeScale1634
import IU11121Truth

/-! A member of the ground for the carrier and the order graph. Products
are the ground's literal ordered pairs, with stronger conditions first. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace IU1634.Native
open IU16410 IU16410.ZFCModel IU11121.Forcing
variable (V : ZFCModel.{0})

abbrev Poset := Order V.toSets
def Coded (P : Poset V) :=
  ∃ A L, (∀ p, V.mem p A ↔ P.valid p) ∧ V.Rel A A L P.below

def pairOrder (P Q : Poset V) : Poset V where
  valid t := ∃ p q, P.valid p ∧ Q.valid q ∧ t = V.ordered p q
  below t u := ∃ p q r s, t = V.ordered p q ∧ u = V.ordered r s ∧ P.below p r ∧ Q.below q s
  refl := by
    rintro _ ⟨p,q,h,k,rfl⟩
    exact ⟨_,_,_,_,rfl,rfl,P.refl _ h,Q.refl _ k⟩
  trans := by
    rintro t u v ⟨p,q,hp,hq,rfl⟩ ⟨r,s,hr,hs,rfl⟩ ⟨a,b,ha,hb,rfl⟩
      ⟨_,_,_,_,e,f,i,j⟩ ⟨_,_,_,_,g,h,k,l⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) f
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) g
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) h
    exact ⟨_,_,_,_,rfl,rfl,P.trans hp hr ha i k,Q.trans hq hs hb j l⟩

variable {V} {P Q : Poset V} {p q r s : V.obj}

theorem pair_valid : (pairOrder V P Q).valid (V.ordered p q) ↔ P.valid p ∧ Q.valid q := by
  constructor
  · rintro ⟨_,_,a,b,e⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact ⟨a,b⟩
  · exact fun h => ⟨p,q,h.1,h.2,rfl⟩

theorem pair_below : (pairOrder V P Q).below (V.ordered p q) (V.ordered r s) ↔
    P.below p r ∧ Q.below q s := by
  constructor
  · rintro ⟨_,_,_,_,e,f,a,b⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) f
    exact ⟨a,b⟩
  · exact fun h => ⟨_,_,_,_,rfl,rfl,h⟩

theorem pair_refines : Refines (pairOrder V P Q) (V.ordered p q) (V.ordered r s) ↔
    Refines P p r ∧ Refines Q q s := by
  simp only [IU11121.Forcing.Refines,pair_valid,pair_below]
  tauto

theorem pair_coded (h : Coded V P) (k : Coded V Q) : Coded V (pairOrder V P Q) := by
  obtain ⟨A,L,a,l⟩ := h
  obtain ⟨B,R,b,r⟩ := k
  obtain ⟨C,c⟩ := V.cartesian A B
  obtain ⟨W,w⟩ := V.defineRel C C (fun t u => ∃ p q i j,
    t = V.ordered p q ∧ u = V.ordered i j ∧ V.atPair L p i ∧ V.atPair R q j) (by slots1634)
  refine ⟨C,W,fun t => ?_,w.1,?_⟩
  · rw [c]
    simp only [a,b]
    rfl
  · intro t u ht hu
    rw [w.2 _ _ ht hu]
    obtain ⟨p,q,hp,hq,rfl⟩ := (c _).mp ht
    obtain ⟨i,j,hi,hj,rfl⟩ := (c _).mp hu
    rw [pair_below,← l.2 _ _ hp hi,← r.2 _ _ hq hj]
    constructor
    · rintro ⟨_,_,_,_,e,f,lp,rq⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) f
      exact ⟨lp,rq⟩
    · exact fun h => ⟨_,_,_,_,rfl,rfl,h⟩

def small (V : ZFCModel.{0}) (k d : V.obj) := ∃ i, V.mem i k ∧ V.AtMost d i

theorem small_def {X : Type} {C : V.Ctx X} {f g : X → V.obj} (a : DF C f) (b : DF C g) :
    DP C (fun x => small V (f x) (g x)) := by
  apply DP.some
  apply DP.both (DP.mem (DF.here _) a.up)
  exact DP.lift3 (fun d i _ => V.AtMost d i) (fun m n _ => D.atMost V m n)
    b.up (DF.here _) (DF.here _)

theorem zero_small {k : V.obj} (h : V.mem V.empty k) : small V k V.empty :=
  ⟨_,h,V.empty,⟨fun _ z => (V.laws.empty_spec _ z).elim,fun _ z => (V.laws.empty_spec _ z).elim⟩,
    fun _ _ z => (V.laws.empty_spec _ z).elim⟩

def Partial (V : ZFCModel.{0}) (X k t : V.obj) :=
  ∃ d, V.sub d X ∧ small V k d ∧ V.Map t d V.two

def add (V : ZFCModel.{0}) (X k : V.obj) : Poset V where
  valid := Partial V X k
  below p q := V.sub q p
  refl := fun _ _ _ h => h
  trans := fun _ _ _ h k _ z => h _ (k _ z)

theorem zero_valid {k : V.obj} (h : V.mem V.empty k) (X : V.obj) :
    (add V X k).valid V.empty :=
  ⟨V.empty,fun _ z => (V.laws.empty_spec _ z).elim,zero_small h,
    fun _ z => (V.laws.empty_spec _ z).elim,fun _ z => (V.laws.empty_spec _ z).elim⟩

theorem add_coded (V : ZFCModel.{0}) (X k : V.obj) : Coded V (add V X k) := by
  obtain ⟨W,w⟩ := V.cartesian X V.two
  obtain ⟨A,a⟩ := V.defineSet (V.power W) (Partial V X k) (by
    unfold Partial
    apply DP.some
    apply DP.both
    · unfold Sets.sub
      slots1634
    apply DP.both
    · exact small_def (DF.const _ k) (DF.here _)
    slots1634)
  obtain ⟨L,l⟩ := V.defineRel A A (fun p q => V.sub q p) (by unfold Sets.sub; slots1634)
  refine ⟨A,L,fun p => ⟨fun hp => ((a p).mp hp).2,fun hp => ?_⟩,l⟩
  apply (a p).mpr
  refine ⟨(V.laws.power_spec _ _).mpr ?_,hp⟩
  obtain ⟨d,u,_,m⟩ := hp
  intro t ht
  obtain ⟨x,hx,e⟩ := m.1 _ ht
  exact (w t).mpr ⟨x,_,u x hx,(m.2 x hx).1,e⟩

end IU1634.Native
