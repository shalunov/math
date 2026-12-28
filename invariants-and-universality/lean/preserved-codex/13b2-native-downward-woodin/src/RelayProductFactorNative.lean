import RelayProductSeedsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {X Y j A B C p f : V.obj}

def ComposedGraph (V : ZFCModel.{0}) (p f q : V.obj) : Prop :=
  ∀ x z, V.atPair q x z ↔ ∃ y, V.atPair p x y ∧ V.atPair f y z

theorem internal_compose_graph (m : V.Map p A B) (n : V.Map f B C)
    {P : V.obj} (cells : V.Product A C P) :
    ∃ q, V.Map q A C ∧ V.mem q (V.power P) ∧ ComposedGraph V p f q := by
  obtain ⟨Q,r⟩ := V.relate A C (push p (V.env f))
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ V.atPair (s 3) y (s 1)) (by sets16410)
  change V.Rel A C Q (fun x z => ∃ y, V.atPair p x y ∧ V.atPair f y z) at r
  have q := (r.map (by
    intro x hx
    have y := m.2 _ hx
    have z := n.2 _ y.1
    exact ⟨_,z.1,⟨_,y.2,z.2⟩,fun b _ ⟨u,p₀,f₀⟩ =>
      (map_at n f₀).symm.trans (congrArg (V.app f) (map_at m p₀).symm)⟩)).1
  refine ⟨Q,q,(V.laws.power_spec _ _).mpr (fun x h => (cells _).mpr (r.1 _ h)),?_⟩
  intro x z
  constructor
  · intro h
    obtain ⟨ha,hc⟩ := pair_domain q h
    exact (r.2 _ _ ha hc).mp h
  · rintro ⟨y,py,fz⟩
    exact (r.2 _ _ (pair_domain m py).1 (pair_domain n fz).2).mpr ⟨_,py,fz⟩

private def CompIn (V : ZFCModel.{0}) (X p f q : V.obj) :=
  ∀ x, V.mem x X → ∀ z, V.mem z X →
    (graphIn V X q x z ↔ ∃ y, V.mem y X ∧ graphIn V X p x y ∧ graphIn V X f y z)

private theorem compIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => CompIn V X (s 0) (s 1) (s 2)) := by
  have p := graphIn_adm V 0 3 5 (by decide) (by decide) (by decide)
  have f := graphIn_adm V 1 5 4 (by decide) (by decide) (by decide)
  have q := graphIn_adm V 2 3 4 (by decide) (by decide) (by decide)
  refine (((q.iff ((p.and f).some 5)).all 4).all 3).congr ?_
  intro Z s
  simp (disch := decide) only [CompIn,Function.update_self,Function.update_of_ne]

theorem elementary_composite_seed (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    {q x y z : V.obj}
    (pX : V.mem p X) (fX : V.mem f X) (qX : V.mem q X)
    (h : ComposedGraph V p f q)
    (xY : V.mem x Y) (yY : V.mem y Y) (zY : V.mem z Y)
    (xy : V.atPair (V.app j p) x y) (yz : V.atPair (V.app j f) y z) :
    V.atPair (V.app j q) x z := by
  have ground : CompIn V X p f q := by
    intro x xx z zx
    refine (graphIn_iff tx qX xx zx).trans ((h _ _).trans ?_)
    constructor
    · rintro ⟨y,py,fz⟩
      have xy := tx _ pX _ py
      have pp := tx _ xy _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
      have yX := tx _ pp _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
      exact ⟨y,yX,(graphIn_iff tx pX xx yX).mpr py,(graphIn_iff tx fX yX zx).mpr fz⟩
    · rintro ⟨y,yX,p,f⟩
      exact ⟨y,(graphIn_iff tx pX xx yX).mp p,(graphIn_iff tx fX yX zx).mp f⟩
  have image := (e.transfer3 (compIn_adm V) pX fX qX).mp ground
  have pj := (e.1.2 _ pX).1
  have fj := (e.1.2 _ fX).1
  have qj := (e.1.2 _ qX).1
  exact (graphIn_iff ty qj xY zY).mp ((image _ xY _ zY).mpr
    ⟨y,yY,(graphIn_iff ty pj xY yY).mpr xy,(graphIn_iff ty fj yY zY).mpr yz⟩)

/-- Compare arbitrary two-seed factor values on one real common support,
and witness the truth of equality/membership by one actual measured set. -/
theorem pair_seed_factor_truth (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    {P PA PB PC u v a b g : V.obj}
    (PD : V.mem (V.power P) X) (AX : V.mem A X) (BX : V.mem B X) (CX : V.mem C X)
    (p : V.Product A B P) (pa : V.Product P A PA) (pb : V.Product P B PB)
    (pc : V.Product P C PC)
    (pAX : V.mem (V.power PA) X) (pBX : V.mem (V.power PB) X)
    (pCX : V.mem (V.power PC) X)
    (fX : V.mem f X) (gX : V.mem g X)
    (ff : V.Map f A C) (gg : V.Map g B C)
    (uA : V.mem u (V.app j A)) (vB : V.mem v (V.app j B))
    (av : V.atPair (V.app j f) u a) (bv : V.atPair (V.app j g) v b) :
    ∃ F Fp Gp, SeedSection V j P (V.ordered u v) F ∧
      V.Map Fp P C ∧ V.Map Gp P C ∧
      V.atPair (V.app j Fp) (V.ordered u v) a ∧
      V.atPair (V.app j Gp) (V.ordered u v) b ∧
      ∀ eq : Bool, ∃ W, (∀ x, V.mem x W ↔ V.mem x P ∧ testAt V eq (V.app Fp x) (V.app Gp x)) ∧
        (V.mem W F ↔ testAt V eq a b) := by
  have pX := tx _ PD _ ((V.laws.power_spec _ _).mpr (fun _ h => h))
  obtain ⟨l,lm,lPX,lRule⟩ := productProjection_exists V p true pa
  obtain ⟨r,rm,rPX,rRule⟩ := productProjection_exists V p false pb
  have lX := tx _ pAX _ lPX
  have rX := tx _ pBX _ rPX
  obtain ⟨fp,fm,fPQ,fc⟩ := internal_compose_graph lm ff pc
  obtain ⟨gp,gm,gPQ,gc⟩ := internal_compose_graph rm gg pc
  have fpX := tx _ pCX _ fPQ
  have gpX := tx _ pCX _ gPQ
  have seed := elementary_product_seed e tx ty AX BX pX p uA vB
  have sY := ty _ (e.1.2 _ pX).1 _ seed
  have uY := ty _ (e.1.2 _ AX).1 _ uA
  have vY := ty _ (e.1.2 _ BX).1 _ vB
  have value_members {f x y : V.obj} (fX : V.mem f X) (h : V.atPair (V.app j f) x y) :
      V.mem y Y :=
    ty _ (ty _ (ty _ (e.1.2 _ fX).1 _ h) _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _
      ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have af := elementary_composite_seed e tx ty lX fX fpX fc sY uY (value_members fX av)
    (elementary_productProjectionRule e tx ty pX lX true lRule _ _ seed) av
  have bg := elementary_composite_seed e tx ty rX gX gpX gc sY vY (value_members gX bv)
    (elementary_productProjectionRule e tx ty pX rX false rRule _ _ seed) bv
  obtain ⟨F,fs⟩ := derived_seed_section (z := V.ordered u v) e tx PD
  exact ⟨F,fp,gp,fs,fm,gm,af,bg,fun eq => factor_truth_seed e tx ty PD CX fpX gpX fm gm seed fs af bg eq⟩

end IU13B2.Dyadic.InternalTree.Loom
