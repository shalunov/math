import RelayExtenderSectionsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {X Y j D z f g F : V.obj}

theorem seed_image_apply (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    {A : V.obj} (dX : V.mem D X) (fX : V.mem f X) (aX : V.mem A X)
    (m : V.Map f D A) (seed : V.mem z (V.app j D)) :
    ∃ v, V.mem v (V.app j A) ∧ V.atPair (V.app j f) z v ∧
      ∀ w, V.atPair (V.app j f) z w → w = v := by
  have total : mapTotalIn V X D A f := by
    intro x xx xd
    have y := m.2 _ xd
    have yX := tx _ aX _ y.1
    exact ⟨_,yX,y.1,(graphIn_iff tx fX xx yX).mpr y.2⟩
  have good : functionalIn V X f := by
    intro i ix a ax b bx r t
    exact (map_at m ((graphIn_iff tx fX ix ax).mp r)).symm.trans
      (map_at m ((graphIn_iff tx fX ix bx).mp t))
  have zy := ty _ (e.1.2 _ dX).1 _ seed
  obtain ⟨v,vY,va,vp⟩ := ((e.transfer3 (mapTotalIn_adm V) dX aX fX).mp total) _ zy seed
  have fY := (e.1.2 _ fX).1
  refine ⟨v,va,(graphIn_iff ty fY zy vY).mp vp,?_⟩
  intro w hw
  have tr := ty _ fY _ hw
  have wY := ty _ tr _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have wY' := ty _ wY _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ((e.transfer3 (functionalIn_adm V) fX fX fX).mp good) _ zy _ wY' _ vY
    ((graphIn_iff ty fY zy wY').mpr hw) vp

def seedValue (V : ZFCModel.{0}) (j z f x : V.obj) :=
  ∃ f', V.atPair j f f' ∧ V.atPair f' z x

/-- One internally coded factor map from a bounded stock of ground functions
to their values at the same image seed. -/
theorem seed_factor_table (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    {A H : V.obj} (dX : V.mem D X) (aX : V.mem A X)
    (stock : ∀ f, V.mem f H → V.mem f X ∧ V.Map f D A)
    (seed : V.mem z (V.app j D)) :
    ∃ F, V.Map F H (V.app j A) ∧
      ∀ f, V.mem f H → V.atPair (V.app j f) z (V.app F f) := by
  obtain ⟨F,r⟩ := V.relate H (V.app j A) (push j (V.env z))
    (fun s => seedValue V (s 2) (s 3) (s 0) (s 1)) (by unfold seedValue; sets16410)
  change V.Rel H (V.app j A) F (seedValue V j z) at r
  obtain ⟨m,s⟩ := r.map (fun f fh => by
    obtain ⟨fX,m⟩ := stock _ fh
    obtain ⟨v,vA,zv,uniq⟩ := seed_image_apply e tx ty dX fX aX m seed
    refine ⟨v,vA,⟨_,(e.1.2 _ fX).2,zv⟩,?_⟩
    rintro y _ ⟨f',f'q,zy⟩
    exact uniq _ ((map_at e.1 f'q).symm ▸ zy))
  refine ⟨F,m,fun f fh => ?_⟩
  obtain ⟨f',p,q⟩ := s _ fh
  exact (map_at e.1 p).symm ▸ q

def testAt (V : ZFCModel.{0}) (eq : Bool) (u v : V.obj) : Prop :=
  if eq then u = v else V.mem u v

private def factorEventIn (V : ZFCModel.{0}) (eq : Bool) (X f g C : V.obj) :=
  ∀ x, V.mem x X → (V.mem x C ↔ ∃ u, V.mem u X ∧ ∃ v, V.mem v X ∧
    graphIn V X f x u ∧ graphIn V X g x v ∧ testAt V eq u v)

private theorem factorEventIn_adm (V : ZFCModel.{0}) (eq : Bool) :
    Adm V (fun X s => factorEventIn V eq X (s 0) (s 1) (s 2)) := by
  have a := graphIn_adm V 0 3 4 (by decide) (by decide) (by decide)
  have b := graphIn_adm V 1 3 5 (by decide) (by decide) (by decide)
  have c : Adm V (fun _ v => testAt V eq (v 4) (v 5)) := by
    cases eq
    · exact Emb.member V 4 5
    · exact Emb.equal V 4 5
  refine (((Emb.member V 3 2).iff (((a.and (b.and c)).some 5).some 4)).all 3).congr ?_
  intro Z v
  simp (disch := decide) only [factorEventIn,Function.update_self,Function.update_of_ne]

/-- The actual equality/membership Boolean value of two represented functions
is exactly the preimage of the corresponding relation between their seed
factor values. The equivalence includes truth on the same ultrafilter. -/
theorem factor_truth_seed (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    {A u v : V.obj} (PD : V.mem (V.power D) X) (aX : V.mem A X)
    (fX : V.mem f X) (gX : V.mem g X) (f₀ : V.Map f D A) (g₀ : V.Map g D A)
    (seed : V.mem z (V.app j D)) (uf : SeedSection V j D z F)
    (uv : V.atPair (V.app j f) z u) (vv : V.atPair (V.app j g) z v) (eq : Bool) :
    ∃ C, (∀ x, V.mem x C ↔ V.mem x D ∧ testAt V eq (V.app f x) (V.app g x)) ∧
      (V.mem C F ↔ testAt V eq u v) := by
  have dX := tx _ PD _ ((V.laws.power_spec _ _).mpr (fun _ t => t))
  obtain ⟨C,c⟩ := V.cut D (push f (V.env g))
    (fun s => ∃ u v, V.atPair (s 1) (s 0) u ∧ V.atPair (s 2) (s 0) v ∧ testAt V eq u v) (by
      cases eq <;> unfold testAt <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> sets16410)
  change ∀ x, V.mem x C ↔ V.mem x D ∧ ∃ u v, V.atPair f x u ∧ V.atPair g x v ∧ testAt V eq u v at c
  have cc (x) : V.mem x C ↔ V.mem x D ∧ testAt V eq (V.app f x) (V.app g x) :=
    (c _).trans (and_congr_right (fun hx =>
      ⟨fun ⟨_,_,fu,gv,p⟩ => Eq.mp (congrArg₂ (testAt V eq) (map_at f₀ fu).symm (map_at g₀ gv).symm) p,
        fun p => ⟨_,_,(f₀.2 _ hx).2,(g₀.2 _ hx).2,p⟩⟩))
  have cd : V.sub C D := fun _ hx => ((cc _).mp hx).1
  have cx := tx _ PD _ ((V.laws.power_spec _ _).mpr cd)
  have ground : factorEventIn V eq X f g C := by
    intro x xx
    constructor
    · intro hx
      obtain ⟨d,u',v',fu,gv,t⟩ := (c _).mp hx
      have ux := tx _ aX _ (pair_domain f₀ fu).2
      have vx := tx _ aX _ (pair_domain g₀ gv).2
      exact ⟨u',ux,v',vx,(graphIn_iff tx fX xx ux).mpr fu,(graphIn_iff tx gX xx vx).mpr gv,t⟩
    · rintro ⟨u',ux,v',vx,fu,gv,t⟩
      have e := (graphIn_iff tx fX xx ux).mp fu
      exact (c _).mpr ⟨(pair_domain f₀ e).1,u',v',e,(graphIn_iff tx gX xx vx).mp gv,t⟩
  have image : factorEventIn V eq Y (V.app j f) (V.app j g) (V.app j C) :=
    (e.transfer3 (factorEventIn_adm V eq) fX gX cx).mp ground
  have zy := ty _ (e.1.2 _ dX).1 _ seed
  have fY := (e.1.2 _ fX).1
  have gY := (e.1.2 _ gX).1
  obtain ⟨u',uA,_,uuniq⟩ := seed_image_apply e tx ty dX fX aX f₀ seed
  obtain ⟨v',vA,_,vuniq⟩ := seed_image_apply e tx ty dX gX aX g₀ seed
  have ue := uuniq _ uv
  have ve := vuniq _ vv
  subst u' v'
  have uY := ty _ (e.1.2 _ aX).1 _ uA
  have vY := ty _ (e.1.2 _ aX).1 _ vA
  refine ⟨C,cc,(uf _).trans ((and_iff_right cd).trans ((image _ zy).trans ?_))⟩
  refine ⟨?_,fun t => ⟨u,uY,v,vY,(graphIn_iff ty fY zy uY).mpr uv,(graphIn_iff ty gY zy vY).mpr vv,t⟩⟩
  rintro ⟨s,sY,t,tY,sf,tg,p⟩
  have ae := uuniq _ ((graphIn_iff ty fY zy sY).mp sf)
  have be := vuniq _ ((graphIn_iff ty gY zy tY).mp tg)
  exact Eq.mp (congrArg₂ (testAt V eq) ae be) p

end IU13B2.Dyadic.InternalTree.Loom
