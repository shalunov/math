import IU13BNativeRule5QuotientCoordinate
import IU13BNativeRule5FactorSpace

/- Local versions of RelayFactorPackNative, RelayPackedWitnessNative and
RelayFactorTargetArgumentNative using DeriveEdge, quotient_map_image and
Factor.elementary_full_function_space on one unary support. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
namespace IU13B1.RankClock.Rule5.Labels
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
    DeriveEdge V X P x t →
    ((∃ f, V.mem f X ∧ DeriveEdge V X F i f ∧ DeriveEdge V X f x a) →
      DeriveEdge V X t i a)

private theorem packedIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => PackedIn V X (s 0) (s 1)) := by
  have p := derive_edge_adm V 0 2 3 (by decide) (by decide) (by decide)
  have f := derive_edge_adm V 1 4 6 (by decide) (by decide) (by decide)
  have z := derive_edge_adm V 6 2 5 (by decide) (by decide) (by decide)
  have t := derive_edge_adm V 3 4 5 (by decide) (by decide) (by decide)
  exact (p.imp (((f.and z).some 6).imp t) |>.all 5 |>.all 4 |>.all 3 |>.all 2)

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
    have h := (derive_edge_iff tx px xX tX).mp xt
    have eq := map_at pm h
    have hr := (rows _ (pair_domain pm h).1 _ _).mpr
      ⟨f,(derive_edge_iff tx fx iX fX).mp fi,(derive_edge_iff tx fX xX aX).mp fa⟩
    exact (derive_edge_iff tx tX iX aX).mpr (eq ▸ hr)
  have tt := (e.transfer3 (packedIn_adm V) px fx px).mp src
  exact (derive_edge_iff ty tY iY aY).mp (tt _ zY _ tY _ iY _ aY
    ((derive_edge_iff ty (e.1.2 _ px).1 zY tY).mpr zt)
    ⟨f,fY,(derive_edge_iff ty (e.1.2 _ fx).1 iY fY).mpr fi,(derive_edge_iff ty fY zY aY).mpr za⟩)

private def PackChoiceIn (V : ZFCModel.{0}) (X P R H : V.obj) :=
  ∀ x, V.mem x X → ∀ t, V.mem t X → ∀ u, V.mem u X → ∀ v, V.mem v X →
    DeriveEdge V X P x t → DeriveEdge V X R t u → DeriveEdge V X H x v →
    DeriveEdge V X R t v

private theorem packChoiceIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => PackChoiceIn V X (s 0) (s 1) (s 2)) := by
  have p := derive_edge_adm V 0 3 4 (by decide) (by decide) (by decide)
  have a := derive_edge_adm V 1 4 5 (by decide) (by decide) (by decide)
  have h := derive_edge_adm V 2 3 6 (by decide) (by decide) (by decide)
  have b := derive_edge_adm V 1 4 6 (by decide) (by decide) (by decide)
  exact (p.imp (a.imp (h.imp b)) |>.all 6 |>.all 5 |>.all 4 |>.all 3)

/-- Witness extraction for a literal represented relation on whole
model-internal argument tuples. A hit in the target relation yields
a witness represented on the same finite seed. The source choice is
made over the entire original support, not against the one target hit. -/
theorem packed_relation_witness_on_same_seed
    {X Y j D TupleStock P R A z t u a₀ : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (dX : V.mem D X) (aX : V.mem A X) (pX : V.mem P X) (rX : V.mem R X)
    (p : V.Map P D TupleStock)
    (boundR : ∀ t u, V.atPair R t u → V.mem u A)
    (boundFn : ∀ f, V.Map f D A → V.mem f X)
    (non : V.mem a₀ A) (zD : V.mem z (V.app j D)) (tY : V.mem t Y) (uY : V.mem u Y)
    (zt : V.atPair (V.app j P) z t) (tu : V.atPair (V.app j R) t u) :
    ∃ H v, V.Map H D A ∧ V.mem H X ∧ V.mem v (V.app j A) ∧
      V.atPair (V.app j H) z v ∧ V.atPair (V.app j R) t v := by
  classical
  obtain ⟨Q,q⟩ := V.relate D A (push P (V.env R))
    (fun s => ∀ t u, V.atPair (s 2) (s 0) t → V.atPair (s 3) t u → V.atPair (s 3) t (s 1))
    (by sets16410)
  change V.Rel D A Q (fun i v => ∀ t u, V.atPair P i t → V.atPair R t u → V.atPair R t v) at q
  obtain ⟨H,hm,hh⟩ := select q (by
    intro i id
    by_cases hit : ∃ a, V.atPair R (V.app P i) a
    · obtain ⟨v,pv⟩ := hit
      refine ⟨v,boundR _ _ pv,?_⟩
      intro t u it _
      exact map_at p it ▸ pv
    · refine ⟨a₀,non,?_⟩
      intro t u it hu
      exact (hit ⟨u,(map_at p it).symm ▸ hu⟩).elim)
  have hX := boundFn _ hm
  have src : PackChoiceIn V X P R H := by
    intro x xX t tX u uX v vX xt tu xv
    have xp := (derive_edge_iff tx pX xX tX).mp xt
    have xh := (derive_edge_iff tx hX xX vX).mp xv
    have rr := (derive_edge_iff tx rX tX uX).mp tu
    have read := hh _ (pair_domain p xp).1 _ _ xp rr
    exact (derive_edge_iff tx rX tX vX).mpr (map_at hm xh ▸ read)
  have trg := (e.transfer3 (packChoiceIn_adm V) pX rX hX).mp src
  have zY := ty _ (e.1.2 _ dX).1 _ zD
  let v := V.app (V.app j H) z
  obtain ⟨va,zv⟩ := (quotient_map_image e tx ty hX dX aX hm).2 _ zD
  have vY := ty _ (e.1.2 _ aX).1 _ va
  refine ⟨H,v,hm,hX,va,zv,(derive_edge_iff ty (e.1.2 _ rX).1 tY vY).mp ?_⟩
  exact trg _ zY _ tY _ uY _ vY
    ((derive_edge_iff ty (e.1.2 _ pX).1 zY tY).mpr zt)
    ((derive_edge_iff ty (e.1.2 _ rX).1 tY uY).mpr tu)
    ((derive_edge_iff ty (e.1.2 _ hX).1 zY vY).mpr zv)

/-- Once the coordinate names have been canonically resampled to one
common seed, the exact original target argument tuple itself is the
value of one internally coded tuple-valued source name. -/
theorem one_name_for_actual_target_arguments
    {X Y j n D A H S U F z s : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (nx : V.mem n X) (ax : V.mem A X) (dx : V.mem D X) (hx : V.mem H X)
    (fx : V.mem F X) (same : V.app j n = n)
    (fix : ∀ i, V.mem i n → V.app j i = i)
    (smap : V.Map s n U) (inside : V.sub U (V.app j A))
    (fm : V.Map F n S)
    (all : ∀ i, V.mem i n → V.mem (V.app F i) X ∧
      V.Map (V.app F i) D A ∧ V.atPair (V.app j (V.app F i)) z (V.app s i))
    (stock : ∀ t, V.mem t H ↔ V.Map t n A)
    (bounded : ∀ P, V.Map P D H → V.mem P X)
    (seed : V.mem z (V.app j D)) :
    ∃ P, V.Map P D H ∧ V.mem P X ∧ V.mem s Y ∧ V.atPair (V.app j P) z s := by
  obtain ⟨P,pm,pr⟩ := pack_original_name_family fm (fun i hi => (all _ hi).2.1) stock
  have px := bounded _ pm
  let t := V.app (V.app j P) z
  obtain ⟨th,zt⟩ := (quotient_map_image e tx ty px dx hx pm).2 _ seed
  have tY := ty _ (e.1.2 _ hx).1 _ th
  have tt := (Factor.elementary_full_function_space e tx ty nx ax hx stock _ tY).mp th
  rw [same] at tt
  have sm : V.Map s n (V.app j A) := ⟨smap.1,fun i hi => ⟨inside _ (smap.2 _ hi).1,(smap.2 _ hi).2⟩⟩
  have zY := ty _ (e.1.2 _ dx).1 _ seed
  have ts : t = s := V.map_ext tt sm (by
    intro i hi
    have ix := tx _ nx _ hi
    obtain ⟨fx',_,fz⟩ := all _ hi
    have atJ := e.atPair tx ty fx (fm.2 _ hi).2
    have iY := (e.1.2 _ ix).1
    rw [fix _ hi] at atJ iY
    have vY := ty _ (e.1.2 _ ax).1 _ (sm.2 _ hi).1
    have r := elementary_pack_original_reads e tx ty px fx pm pr zY tY iY
      (e.1.2 _ fx').1 vY zt atJ fz
    exact map_at tt r)
  exact ⟨P,pm,px,ts ▸ tY,ts ▸ zt⟩

end IU13B1.RankClock.Rule5.Labels
