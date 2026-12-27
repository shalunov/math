import IU611Limits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable (J : Inclusion N M) {C R U A S G T D I X Y W P Q K L' : N.obj}

omit z zn in
theorem denseUp (h : Dense N G D) : Dense M (J.up G) (J.up D) := by
  refine ⟨J.sub.mpr h.1,?_⟩
  intro p hp
  obtain ⟨_,e,rfl⟩ := (J.members _ _).mp hp
  obtain ⟨_,k,s⟩ := h.2 _ e
  exact ⟨_,J.mem.mpr k,J.sub.mpr s⟩

theorem lockUp (h : Locks N W I K L') :
    Locks M (J.up W) (J.up I) (J.up K) (J.up L') := by
  intro x y e
  obtain ⟨Z,hz,m⟩ := (J.members _ _).mp e
  have decomp : ∃ X Y, J.up X = x ∧ J.up Y = y := by
    have k : M.mem (M.pair x y) (J.up Z) := m.symm ▸ (z.pair_spec ..).mpr (.inr rfl)
    obtain ⟨b,_,f⟩ := (J.members _ _).mp k
    have u : M.mem x (J.up b) := f.symm ▸ (z.pair_spec ..).mpr (.inl rfl)
    have v : M.mem y (J.up b) := f.symm ▸ (z.pair_spec ..).mpr (.inr rfl)
    obtain ⟨_,_,l⟩ := (J.members _ _).mp u
    obtain ⟨_,_,w⟩ := (J.members _ _).mp v
    exact ⟨_,_,l,w⟩
  obtain ⟨_,_,rfl,rfl⟩ := decomp
  have l := h _ _ (J.edge.mp e)
  exact ⟨J.edge.mpr l.1,J.edge.mpr l.2⟩

omit z zn in
theorem meetLocal (d : AllDense N G T) (ch : GenericChain M (J.up G) (J.up T) p f)
    (hd : Dense N G D) :
    ∃ n W, M.mem n M.omega ∧ M.atPair f n (J.up W) ∧ N.mem W D := by
  obtain ⟨i,hi,h⟩ := ch.2.2.2 _ (J.mem.mpr ((d _).mpr hd))
  obtain ⟨W,e,k⟩ := (J.members _ _).mp h
  exact ⟨_,W,hi,by rw [k];exact (ch.1.2 _ hi).2,e⟩

theorem resolvesUp (hc : Cantor N C) (e : EquivalenceOn N C R)
    (od : OD N U U R) (k : BadSet N C R U A) (h : Conditions N U A S) (l : Grid N R S G)
    (d : AllDense N G T) (ch : GenericChain M (J.up G) (J.up T) p f) : Resolves M f := by
  constructor
  · intro i hi
    rw [←J.omega] at hi
    obtain ⟨I,b,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨_,hd,v⟩ := denseDecides hc k h l b
    obtain ⟨_,_,hn,t,w⟩ := meetLocal J d ch hd
    obtain ⟨_,_,hj,hk,q⟩ := v _ w
    exact ⟨_,_,twoUp J ▸ J.mem.mpr hj,twoUp J ▸ J.mem.mpr hk,_,_,hn,t,lockUp J q⟩
  obtain ⟨_,hd,v⟩ := denseApart hc e od k h l
  obtain ⟨_,_,hn,t,w⟩ := meetLocal J d ch hd
  obtain ⟨_,_,_,hi,_,_,ne,q⟩ := v _ w
  exact ⟨_,_,_,J.omega ▸ J.mem.mpr hi,fun b => ne (J.injective b),_,_,hn,t,lockUp J q⟩

def Both (M : Sets.{u}) (c r g : M.obj) :=
  ∀ w, M.mem w g → ∃ x y z, M.mem x c ∧ M.mem y c ∧ M.mem z c ∧
    M.atPair w x y ∧ M.atPair w z y ∧ M.atPair r x y ∧ ¬ M.atPair r z y

theorem bothUp (rel : Restricts J c r C R) (e : EquivalenceOn N C R)
    (od : OD N U U R) (k : BadSet N C R U A) (h : Conditions N U A S) (l : Grid N R S G) :
    Both M c r (J.up G) := by
  intro w hw
  obtain ⟨_,m,rfl⟩ := (J.members _ _).mp hw
  obtain ⟨_,_,hp,hq,t,b⟩ := (l _).mp m
  obtain ⟨_,_,_,hx,hy,hz,v,tw,n⟩ := compatibleSplit rel.1 e od k h hp hq t
  have y := conditionReal k h hq _ hy
  have a := rel.2.2.1
  have g := rel.2.2.2
  exact ⟨_,_,_,(a _).mp tw.1,(a _).mp y,(a _).mp tw.2.1,
    J.edge.mpr ((b _).mpr ⟨_,_,hx,hy,rfl⟩),J.edge.mpr ((b _).mpr ⟨_,_,hz,hy,rfl⟩),
    (g _ _ tw.1 y).mp v,fun u => n ((g _ _ tw.2.1 y).mpr u)⟩

theorem everyLocalStart (ad : ADPlus M) (hc : Cantor M c) (rel : Restricts J c r C R)
    (e : EquivalenceOn N C R) (od : OD N U U R) (k : BadSet N C R U A)
    (h : Conditions N U A S) (l : Grid N R S G) (d : AllDense N G T)
    (sm : SmallUp J G) (ct : SmallUp J T) (hw : N.mem W G) :
    ∃ f x y, GenericChain M (J.up G) (J.up T) (J.up W) f ∧ Resolves M f ∧ Limits M c f x y := by
  have dense (v) (hv : M.mem v (J.up T)) : Dense M (J.up G) v := by
    obtain ⟨_,m,rfl⟩ := (J.members _ _).mp hv
    exact denseUp J ((d _).mp m)
  obtain ⟨f,u⟩ := genericChain ad.dc hc (atMostTrans sm (omegaSmall M)) ct dense (J.mem.mpr hw)
  have v := resolvesUp J rel.1 e od k h l d u
  have live : Live M c (J.up G) := by
    intro w m
    obtain ⟨_,_,_,x,y,_,a,_⟩ := bothUp J rel e od k h l _ m
    exact ⟨_,_,x,y,a⟩
  obtain ⟨_,_,p⟩ := limitExists hc live u v
  exact ⟨_,_,_,u,v,p⟩

end IU611.Hjorth
