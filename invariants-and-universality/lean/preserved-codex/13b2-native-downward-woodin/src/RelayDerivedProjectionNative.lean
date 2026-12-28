import RelayDerivedCompleteNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {X Y j D E p z : V.obj}

def mapTotalIn (V : ZFCModel.{0}) (X D E f : V.obj) :=
  ∀ x, V.mem x X → V.mem x D → ∃ y, V.mem y X ∧ V.mem y E ∧ graphIn V X f x y

theorem mapTotalIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X v => mapTotalIn V X (v 0) (v 1) (v 2)) := by
  have q := graphIn_adm V 2 3 4 (by decide) (by decide) (by decide)
  refine (((Emb.member V 3 0).imp (((Emb.member V 4 1).and q).some 4)).all 3).congr ?_
  intro Z v
  simp (disch := decide) only [mapTotalIn,Function.update_self,Function.update_of_ne]

private def preimageIn (V : ZFCModel.{0}) (X p B C : V.obj) :=
  ∀ x, V.mem x X → (V.mem x C ↔ ∃ y, V.mem y X ∧ graphIn V X p x y ∧ V.mem y B)

private theorem preimageIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X v => preimageIn V X (v 0) (v 1) (v 2)) := by
  have q := graphIn_adm V 0 3 4 (by decide) (by decide) (by decide)
  refine (((Emb.member V 3 2).iff ((q.and (Emb.member V 4 1)).some 4)).all 3).congr ?_
  intro Z v
  simp (disch := decide) only [preimageIn,Function.update_self,Function.update_of_ne]

/-- Actual coherent transport between derived sections along an arbitrary
ground projection. This is the pre-extender projection identity on every
ground subset, not an assumed preservation of the ultrapower construction. -/
theorem derived_seed_projection
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (PD : V.mem (V.power D) X) (PE : V.mem (V.power E) X) (pX : V.mem p X)
    (q : V.Map p D E) (seed : V.mem z (V.app j D)) :
    ∃ w F₁ F₂, V.mem w (V.app j E) ∧ V.atPair (V.app j p) z w ∧
      SeedSection V j D z F₁ ∧ SeedSection V j E w F₂ ∧
      ∀ B, V.sub B E → ∃ C,
        (∀ x, V.mem x C ↔ V.mem x D ∧ V.mem (V.app p x) B) ∧
        (V.mem C F₁ ↔ V.mem B F₂) := by
  have subD (A) (s : V.sub A D) := tx _ PD _ ((V.laws.power_spec _ _).mpr s)
  have subE (A) (s : V.sub A E) := tx _ PE _ ((V.laws.power_spec _ _).mpr s)
  have dX := subD D (fun _ h => h)
  have eX := subE E (fun _ h => h)
  have zY := ty _ (e.1.2 _ dX).1 _ seed
  have total : mapTotalIn V X D E p := by
    intro x xx xd
    have y := q.2 _ xd
    have yX := tx _ eX _ y.1
    exact ⟨_,yX,y.1,(graphIn_iff tx pX xx yX).mpr y.2⟩
  have mt : mapTotalIn V Y (V.app j D) (V.app j E) (V.app j p) :=
    (e.transfer3 (mapTotalIn_adm V) dX eX pX).mp total
  obtain ⟨w,wY,we,zw⟩ := mt _ zY seed
  have pY := (e.1.2 _ pX).1
  have zw' := (graphIn_iff ty pY zY wY).mp zw
  have inject : functionalIn V X p := by
    intro i ix a ax b bx t s
    exact (map_at q ((graphIn_iff tx pX ix ax).mp t)).symm.trans
      (map_at q ((graphIn_iff tx pX ix bx).mp s))
  have func : functionalIn V Y (V.app j p) :=
    (e.transfer3 (functionalIn_adm V) pX pX pX).mp inject
  obtain ⟨F₁,h₁⟩ := derived_seed_section (z := z) e tx PD
  obtain ⟨F₂,h₂⟩ := derived_seed_section (z := w) e tx PE
  refine ⟨w,F₁,F₂,we,zw',h₁,h₂,?_⟩
  intro B be
  obtain ⟨C,c⟩ := V.cut D (push p (V.env B))
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem y (s 2)) (by sets16410)
  change ∀ x, V.mem x C ↔ V.mem x D ∧ ∃ y, V.atPair p x y ∧ V.mem y B at c
  have cc (x) : V.mem x C ↔ V.mem x D ∧ V.mem (V.app p x) B :=
    (c _).trans (and_congr_right (fun h =>
      ⟨fun ⟨y,e,m⟩ => (map_at q e).symm ▸ m,fun m => ⟨_,(q.2 _ h).2,m⟩⟩))
  have cd : V.sub C D := fun _ a => ((c _).mp a).1
  have bX := subE _ be
  have cX := subD _ cd
  have pre : preimageIn V X p B C := by
    intro x xx
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨xd,y,xy,yb⟩ := (c _).mp h
      have yX := tx _ bX _ yb
      exact ⟨y,yX,(graphIn_iff tx pX xx yX).mpr xy,yb⟩
    · rintro ⟨y,yX,xy,yb⟩
      have t := (graphIn_iff tx pX xx yX).mp xy
      exact (c _).mpr ⟨(pair_domain q t).1,y,t,yb⟩
  have image : preimageIn V Y (V.app j p) (V.app j B) (V.app j C) :=
    (e.transfer3 (preimageIn_adm V) pX bX cX).mp pre
  refine ⟨C,cc,(h₁ _).trans ((and_iff_right cd).trans ?_)⟩
  refine (image _ zY).trans (Iff.trans ?_ ((h₂ _).trans (and_iff_right be)).symm)
  exact ⟨fun ⟨y,yY,zy,yb⟩ => func _ zY _ yY _ wY zy zw ▸ yb,
    fun wb => ⟨w,wY,zw,wb⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
