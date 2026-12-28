import RelayFactorArgumentRosterNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def PackReads (V : ZFCModel.{0}) (F x t : V.obj) :=
  ∀ i a, V.atPair t i a ↔ ∃ f, V.atPair F i f ∧ V.atPair f x a

/-- Compose an actual family of original source names over one common
support into one actual tuple-valued source function. All internal
coordinates are retained in its relational graph. -/
theorem pack_original_name_family
    {n D A S F TupleStock : V.obj}
    (fm : V.Map F n S) (name : ∀ i, V.mem i n → V.Map (V.app F i) D A)
    (tuples : ∀ t, V.mem t TupleStock ↔ V.Map t n A) :
    ∃ P, V.Map P D TupleStock ∧ ∀ x, V.mem x D → PackReads V F x (V.app P x) := by
  have one x (xd : V.mem x D) : ∃ t, V.mem t TupleStock ∧ PackReads V F x t := by
    obtain ⟨T,r⟩ := V.relate n A (push F (V.env x))
      (fun s => ∃ f, V.atPair (s 2) (s 0) f ∧ V.atPair f (s 3) (s 1)) (by sets16410)
    change V.Rel n A T (fun i a => ∃ f, V.atPair F i f ∧ V.atPair f x a) at r
    obtain ⟨m,z⟩ := r.map (by
      intro i hi
      have hh := (name _ hi).2 _ xd
      refine ⟨_,hh.1,⟨_,(fm.2 _ hi).2,hh.2⟩,?_⟩
      rintro a _ ⟨f,fF,fa⟩
      have eq := map_at fm fF
      subst f
      exact (map_at (name _ hi) fa).symm)
    refine ⟨T,(tuples _).mpr m,?_⟩
    intro i a
    constructor
    · intro atT
      obtain ⟨j,b⟩ := pair_domain m atT
      exact (r.2 _ _ j b).mp atT
    · rintro ⟨f,if₀,fa⟩
      have j := (pair_domain fm if₀).1
      have eq := map_at fm if₀
      subst f
      exact (r.2 _ _ j (pair_domain (name _ j) fa).2).mpr ⟨_,if₀,fa⟩
  obtain ⟨P,r⟩ := V.relate D TupleStock (V.env F)
    (fun s => PackReads V (s 2) (s 0) (s 1)) (by unfold PackReads; sets16410)
  change V.Rel D TupleStock P (PackReads V F) at r
  obtain ⟨mp,rr⟩ := r.map (by
    intro x xd
    obtain ⟨t,ts,tr⟩ := one x xd
    refine ⟨t,ts,tr,?_⟩
    intro u us ur
    have tu := (tuples _).mp ts
    have uu := (tuples _).mp us
    apply V.laws.ext
    intro p
    constructor
    · intro up
      obtain ⟨i,_,rfl⟩ := uu.1 _ up
      exact (tr _ _).mpr ((ur _ _).mp up)
    · intro tp
      obtain ⟨i,_,rfl⟩ := tu.1 _ tp
      exact (ur _ _).mpr ((tr _ _).mp tp))
  exact ⟨P,mp,rr⟩

private def PackedIn (V : ZFCModel.{0}) (X P F : V.obj) :=
  ∀ x, V.mem x X → ∀ t, V.mem t X → ∀ i, V.mem i X → ∀ a, V.mem a X →
    graphIn V X P x t →
    ((∃ f, V.mem f X ∧ graphIn V X F i f ∧ graphIn V X f x a) →
      graphIn V X t i a)

private theorem packedIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => PackedIn V X (s 0) (s 1)) := by
  have p := graphIn_adm V 0 2 3 (by decide) (by decide) (by decide)
  have f := graphIn_adm V 1 4 6 (by decide) (by decide) (by decide)
  have z := graphIn_adm V 6 2 5 (by decide) (by decide) (by decide)
  have t := graphIn_adm V 3 4 5 (by decide) (by decide) (by decide)
  refine (p.imp (((f.and z).some 6).imp t) |>.all 5 |>.all 4 |>.all 3 |>.all 2).congr ?_
  intro X s
  simp (disch := decide) only [PackedIn,Function.update_self,Function.update_of_ne]

/-- A represented tuple has the exact joint evaluation of all
same-support named coordinate values, on the actual image seed. -/
theorem elementary_pack_original_reads
    {X Y j D TupleStock P F z t i f a : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (px : V.mem P X) (fx : V.mem F X)
    (pm : V.Map P D TupleStock) (rows : ∀ x, V.mem x D → PackReads V F x (V.app P x))
    (zY : V.mem z Y) (tY : V.mem t Y) (iY : V.mem i Y)
    (fY : V.mem f Y) (aY : V.mem a Y)
    (zt : V.atPair (V.app j P) z t) (fi : V.atPair (V.app j F) i f) (za : V.atPair f z a) :
    V.atPair t i a := by
  have src : PackedIn V X P F := by
    intro x xX t tX i iX a aX xt
    rintro ⟨f,fX,fi,fa⟩
    have h := (graphIn_iff tx px xX tX).mp xt
    have eq := map_at pm h
    have hr := (rows _ (pair_domain pm h).1 _ _).mpr
      ⟨f,(graphIn_iff tx fx iX fX).mp fi,(graphIn_iff tx fX xX aX).mp fa⟩
    exact (graphIn_iff tx tX iX aX).mpr (eq ▸ hr)
  have tt := (e.transfer3 (packedIn_adm V) px fx px).mp src
  exact (graphIn_iff ty tY iY aY).mp (tt _ zY _ tY _ iY _ aY
    ((graphIn_iff ty (e.1.2 _ px).1 zY tY).mpr zt)
    ⟨f,fY,(graphIn_iff ty (e.1.2 _ fx).1 iY fY).mpr fi,(graphIn_iff ty fY zY aY).mpr za⟩)

end IU13B2.Dyadic.InternalTree.Loom
