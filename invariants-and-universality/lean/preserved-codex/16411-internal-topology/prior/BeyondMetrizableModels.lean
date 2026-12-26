import SINSelection

/-!
# Beyond metrizable hosts in the very same models of §16.4.10

The owner uses first countability in MetrizableSIN and in UniversalSIN.
Here both guest and host can have arbitrary character. The two extra
topological inputs below concern individual group constructions. Neither
mentions a universal object, a consistency result, or an omission statement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
universe u
namespace IU16411
open IU16410
variable {M : ZFCModel.{u}}

structure HausdorffSIN (G : GroupCode M) (t : M.obj) : Prop extends GroupTopology G t where
  hausdorff : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → x ≠ y →
    ∃ U V, M.mem U t ∧ M.mem V t ∧ M.mem x U ∧ M.mem y V ∧
      ∀ z, M.mem z U → ¬M.mem z V
  sin : ∀ U, M.mem U t → M.mem G.id U →
    ∃ V, M.mem V t ∧ M.mem G.id V ∧ M.sub V U ∧
      ∀ g x, M.mem g G.carrier → M.mem x V →
        M.mem (G.prod (G.prod g x) (G.inverse g)) V

def AllSINAtK (N : ZFCModel.{u}) : Prop :=
  ∃ H : GroupCode N, ∃ t, HausdorffSIN H t ∧ WeightEq H t N.K ∧
    ∀ G : GroupCode N, ∀ s, HausdorffSIN G s → WeightLE G s N.K →
      ∃ f, TopEmbedding G H s t f

/-- Local metrizable quotients refining the identity neighborhoods. The
list of target groups is one internal graph, as required by CentralOmission. -/
def Factors (N : ZFCModel.{u}) : Prop :=
  ∀ G : GroupCode N, ∀ s, HausdorffSIN G s → WeightLE G s N.K →
    ∃ A : HostList N, N.AtMost A.index N.K ∧
      (∀ i, N.mem i A.index → ∃ t, MetrizableSIN (A.entry i) t ∧ WeightLE (A.entry i) t N.K) ∧
      ∀ U, N.mem U s → N.mem G.id U → ∃ i, N.mem i A.index ∧ ∃ t q V,
        MetrizableSIN (A.entry i) t ∧ WeightLE (A.entry i) t N.K ∧
        Hom G (A.entry i) q ∧ ContinuousOn N G.carrier s t q ∧
        N.mem V t ∧ N.mem (A.entry i).id V ∧
        ∀ y, N.mem y G.carrier → N.mem (N.app q y) V → N.mem y U

/-- The ordinary topological power of one group. In particular its points
are exactly the functions in the model. No diagonal map is supplied. -/
structure Power (H P : GroupCode M) (t T : M.obj) : Prop where
  space : HausdorffSIN P T
  weight : WeightEq P T M.K
  carrier : ∀ y, M.mem y P.carrier ↔ M.Map y M.K H.carrier
  unit : ∀ i, M.mem i M.K → M.app P.id i = H.id
  mul : ∀ x y, M.mem x P.carrier → M.mem y P.carrier → ∀ i, M.mem i M.K →
    M.app (P.prod x y) i = H.prod (M.app x i) (M.app y i)
  projection : ∀ i, M.mem i M.K → ∀ V, M.mem V t → ∀ x, M.mem x P.carrier →
    M.mem (M.app x i) V → ∃ W, M.mem W T ∧ M.mem x W ∧ ∀ y, M.mem y W → M.mem (M.app y i) V
  initial : ∀ G : GroupCode M, ∀ s f, GroupTopology G s → M.Map f G.carrier P.carrier →
    (∀ i, M.mem i M.K → ∀ V, M.mem V t → ∀ x, M.mem x G.carrier →
      M.mem (M.app (M.app f x) i) V → ∃ U, M.mem U s ∧ M.mem x U ∧
        ∀ y, M.mem y U → M.mem (M.app (M.app f y) i) V) →
    ContinuousOn M G.carrier s T f

def Powers (N : ZFCModel.{u}) : Prop :=
  ∀ H : GroupCode N, ∀ t, MetrizableSIN H t → WeightEq H t N.K →
    ∃ P : GroupCode N, ∃ T, Power H P t T

variable {G H P : GroupCode M} {s t T : M.obj}

/-- At every basic set through the identity obtain a continuous homomorphism
to the given metrizable host, with a sufficiently small inverse image. -/
theorem coordinates (fac : Factors M) (hs : HausdorffSIN G s) (w : WeightLE G s M.K)
    (univ : ∀ L : GroupCode M, ∀ u, MetrizableSIN L u → WeightLE L u M.K →
      ∃ f, TopEmbedding L H u t f) (R : M.obj) :
    ∃ C F, M.Map F M.K C ∧ ∀ i, M.mem i M.K → Good G H s t R i (M.app F i) := by
  classical
  obtain ⟨A,_,_,refineU⟩ := fac G s hs w
  obtain ⟨C,bound⟩ := maps_bounded M G.carrier H.carrier
  refine ⟨C,select (good_def hs.toGroupTopology t R) ?_⟩
  intro i _
  have existsU : ∃ U, M.mem U s ∧ M.mem G.id U ∧
      ∀ V, M.mem V s → M.mem G.id V → Section M R i V → V = U := by
    by_cases h : ∃ U, M.mem U s ∧ M.mem G.id U ∧ Section M R i U
    · obtain ⟨U,hu,he,k⟩ := h
      exact ⟨U,hu,he,fun V _ _ kv => M.laws.ext V U fun x => (kv x).trans (k x).symm⟩
    · exact ⟨G.carrier,hs.univ,G.unit_mem,fun V hv he kv => (h ⟨V,hv,he,kv⟩).elim⟩
  obtain ⟨U,hu,he,uniq⟩ := existsU
  obtain ⟨j,_,u,q,V,hsin,hw,hq,hc,hv,hid,sub⟩ := refineU U hu he
  obtain ⟨e,hem⟩ := univ (A.entry j) u hsin hw
  obtain ⟨f,hf,ev⟩ := compose hq hem.1.1
  refine ⟨f,bound f hf.1,hf,?_,?_⟩
  · intro W hW x hx hfx
    rw [ev x hx] at hfx
    obtain ⟨Z,hZ,hqx,k⟩ := hem.2.1 W hW _ (hq.1.2 x hx).1 hfx
    obtain ⟨Y,hY,hxY,k'⟩ := hc Z hZ x hx hqx
    refine ⟨Y,hY,hxY,?_⟩
    intro y hy
    rw [ev y (hs.subsets _ hY _ hy)]
    exact k _ (k' y hy)
  · intro B hb hB hsec
    rw [uniq B hb hB hsec]
    obtain ⟨W,hW,hid',k⟩ := hem.2.2 V hv _ (A.entry j).unit_mem hid
    rw [hem.1.1.2.1] at hid'
    refine ⟨W,hW,hid',?_⟩
    intro y hy hfy
    rw [ev y hy] at hfy
    exact sub y hy (k _ (hq.1.2 y hy).1 hfy)

/-- A continuous homomorphism reflecting neighborhoods of the identity
reflects all neighborhoods. Hausdorffness then forces injectivity. -/
theorem embedding {f : M.obj} (hs : HausdorffSIN G s) (ht : GroupTopology H t)
    (hf : Hom G H f) (hc : ContinuousOn M G.carrier s t f)
    (small : ∀ U, M.mem U s → M.mem G.id U → ∃ V, M.mem V t ∧ M.mem H.id V ∧
      ∀ y, M.mem y G.carrier → M.mem (M.app f y) V → M.mem y U) :
    TopEmbedding G H s t f := by
  have refl (U) (hu : M.mem U s) (x) (hx : M.mem x G.carrier) (hxu : M.mem x U) :
      ∃ V, M.mem V t ∧ M.mem (M.app f x) V ∧
        ∀ y, M.mem y G.carrier → M.mem (M.app f y) V → M.mem y U := by
    have hu' : M.mem (G.prod x G.id) U := by
      rw [GroupCode.prod,(G.unit_law x hx).2]; exact hxu
    obtain ⟨_,B,_,hb,hx',he,k⟩ := hs.mul x _ hx G.unit_mem U hu hu'
    obtain ⟨W,hw,hw1,sub⟩ := small B hb he
    have hi : M.mem (G.inverse x) G.carrier := (G.unary.2 _ hx).1
    have heq : H.prod (M.app f (G.inverse x)) (M.app f x) = H.id := by
      rw [← hf.2.2 _ _ hi hx, GroupCode.prod, GroupCode.inverse, (G.inv_law x hx).1, hf.2.1]
    obtain ⟨_,V,_,hv,hfx,hv',l⟩ := ht.mul _ _ (hf.1.2 _ hi).1 (hf.1.2 x hx).1 W hw
      (heq.symm ▸ hw1)
    refine ⟨V,hv,hv',?_⟩
    intro y hy hfy
    have h : M.mem (M.app f (G.prod (G.inverse x) y)) W := by
      rw [hf.2.2 _ _ hi hy]
      exact l _ _ hfx hfy
    have h' := k x _ hx' (sub _ (closed G hi hy) h)
    unfold GroupCode.prod at h'
    rw [← G.assoc _ _ _ hx hi hy, GroupCode.inverse, (G.inv_law x hx).2,
      (G.unit_law y hy).1] at h'
    exact h'
  refine ⟨⟨hf,?_⟩,hc,refl⟩
  intro x y hx hy eq
  by_contra ne
  obtain ⟨U,_,hu,_,hxu,hyv,disj⟩ := hs.hausdorff x y hx hy ne
  obtain ⟨_,_,hfx,k⟩ := refl U hu x hx hxu
  exact disj y (k y hy (eq ▸ hfx)) hyv

theorem diagonal (fac : Factors M) (pow : Power H P t T)
    (univ : ∀ L : GroupCode M, ∀ u, MetrizableSIN L u → WeightLE L u M.K →
      ∃ f, TopEmbedding L H u t f) (hs : HausdorffSIN G s) (w : WeightLE G s M.K) :
    ∃ f, TopEmbedding G P s T f := by
  obtain ⟨R,basis⟩ := w
  obtain ⟨C,F,hF,good⟩ := coordinates fac hs ⟨R,basis⟩ univ R
  obtain ⟨r,hr,ev⟩ := transpose hF (fun i hi => (good i hi).1.1) pow.carrier
  have valr (x) (hx : M.mem x G.carrier) := (hr.2 x hx).1
  have hom : Hom G P r := by
    refine ⟨hr,?_,?_⟩
    · apply ext ((pow.carrier _).mp (valr _ G.unit_mem)) ((pow.carrier _).mp P.unit_mem)
      intro i hi
      rw [ev _ G.unit_mem i hi, pow.unit i hi, (good i hi).1.2.1]
    · intro x y hx hy
      apply ext ((pow.carrier _).mp (valr _ (closed G hx hy)))
        ((pow.carrier _).mp (closed P (valr x hx) (valr y hy)))
      intro i hi
      rw [ev _ (closed G hx hy) i hi, pow.mul _ _ (valr x hx) (valr y hy) i hi, ev x hx i hi,
        ev y hy i hi, (good i hi).1.2.2 x y hx hy]
  refine ⟨r, embedding hs pow.space.toGroupTopology hom ?_ ?_⟩
  · apply pow.initial G s r hs.toGroupTopology hr
    intro i hi V hv x hx h
    rw [ev x hx i hi] at h
    obtain ⟨U,hu,hxU,k⟩ := (good i hi).2.1 V hv x hx h
    refine ⟨U,hu,hxU,?_⟩
    intro y hy
    rw [ev y (hs.subsets U hu y hy) i hi]
    exact k y hy
  · intro U hu hid
    obtain ⟨i,B,hi,hb,he,sub,sect⟩ := basis U hu _ G.unit_mem hid
    obtain ⟨V,hv,hv1,k⟩ := (good i hi).2.2 B hb he sect
    obtain ⟨W,hw,hw1,l⟩ := pow.projection i hi V hv _ P.unit_mem ((pow.unit i hi).symm ▸ hv1)
    refine ⟨W,hw,hw1,?_⟩
    intro y hy h
    have h' := l _ h
    rw [ev y hy i hi] at h'
    exact sub _ (k y hy h')

theorem ground (fac : Factors M) (powers : Powers M) (host : MetrizableSINAtK M) :
    AllSINAtK M := by
  obtain ⟨H,t,hs,hw,hu⟩ := host
  obtain ⟨P,T,pow⟩ := powers H t hs hw
  exact ⟨P,T,pow.space,pow.weight,fun _ _ => diagonal fac pow hu⟩

/-- One actual internal p = 2 guest, with one fixed central involution killed
by every homomorphism into the proposed SIN host. -/
theorem central (fac : Factors M) (src : NegativeSources M)
    (hc : M.Equinum (M.power M.omega) M.K) (cf : M.Cofinality M.omegaOne M.K)
    (hs : HausdorffSIN H t) (w : WeightLE H t M.K) :
    ∃ S : GroupCode M, S.Profile M.omegaTwo M.two ∧ HausdorffSIN S (M.power S.carrier) ∧
      WeightLE S (M.power S.carrier) M.K ∧ ∃ z, S.central z ∧ z ≠ S.id ∧ S.powerOne z M.two ∧
        ∀ f, Hom S H f → M.app f z = H.id := by
  obtain ⟨A,hcard,met,refineU⟩ := fac H t hs w
  have ha : SmallList A M.K := by
    refine ⟨hcard,?_⟩
    intro i hi
    obtain ⟨u,hm,hw⟩ := met i hi
    exact src.metrizable_size _ hc _ u hm hw
  obtain ⟨S,shape,z,hz,ne,hp,kill⟩ :=
    src.central M.omega M.K M.omegaOne M.omegaTwo M.two ⟨src.omega_card,.inl rfl⟩
      M.laws.K_spec.1 hc cf (one_lt_K M) M.laws.omegaTwo_spec (.inl rfl) A ha
  have ds := discreteSIN S
  refine ⟨S,shape,⟨ds.toGroupTopology,ds.hausdorff,ds.sin⟩,
    discreteWeightLE S (guest_le shape.size),z,hz,ne,hp,?_⟩
  intro f hf
  by_contra sep
  have hzf := (hf.1.2 _ hz.1).1
  obtain ⟨U,_,hu,_,he,hy,disj⟩ := hs.hausdorff _ _ H.unit_mem hzf (Ne.symm sep)
  obtain ⟨i,hi,_,q,V,_,_,hq,_,_,hv,k⟩ := refineU U hu he
  obtain ⟨r,hr,ev⟩ := compose hf hq
  have e := kill i hi r hr
  rw [ev z hz.1] at e
  exact disj _ (k _ hzf (e.symm ▸ hv)) hy

theorem extension (fac : Factors M) (src : NegativeSources M)
    (om : ContinuumOmission M) : ¬ AllSINAtK M := by
  rintro ⟨H,t,hs,hw,hu⟩
  obtain ⟨S,_,ds,w,z,hz,ne,_,kill⟩ := central fac src om.2.1 om.2.2.1 hs hw.1
  obtain ⟨f,ef⟩ := hu S _ ds w
  exact ne (ef.1.2 z S.id hz.1 S.unit_mem ((kill f ef.1.1).trans ef.1.1.2.1.symm))

/-- Conditional relative consistency in the owner's own language, with
the very same ground and extension, and no metrizability restriction. -/
theorem beyond_metrizable_same_models
    (prepare : GCHPreparation)
    (force : ForcingConstruction)
    (metrics : ∀ N : ZFCModel.{0}, N.GCH → MetricSources N)
    (negative : ∀ N : ZFCModel.{0}, NegativeSources N)
    (fac : ∀ N : ZFCModel.{0}, Factors N)
    (powers : ∀ N : ZFCModel.{0}, N.GCH → Powers N)
    (h : ConZFC) :
    (∃ E : CohenExtension.{0}, Contrast E ∧ AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension) ∧
      Independent AllSINAtK := by
  obtain ⟨E,report⟩ :=
    (fixed_cardinal_consistency_contrast prepare force metrics negative h).1
  have pos := ground (fac E.ground) (powers E.ground report.groundGCH) report.groundSIN
  have neg := extension (fac E.extension) (negative E.extension) report.extensionOmission
  exact ⟨⟨E,report,pos,neg⟩,⟨E.ground,pos⟩,⟨E.extension,neg⟩⟩

end IU16411
