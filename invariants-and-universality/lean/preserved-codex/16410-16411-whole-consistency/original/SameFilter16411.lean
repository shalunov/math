import UniversalPower16411
import CohenConcreteExtension16410

/-! On the literal original CohenExtension. The public forcing and
metrization theorems are used directly. No model witness is chosen
by either of the remaining group producers. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace IU16411
open IU16410
variable {M : ZFCModel.{0}}

/-- The same involution is killed simultaneously in the proposed
arbitrary SIN host and in every member of its separating family. -/
def CentralTest (N : ZFCModel.{0}) : Prop :=
  ∀ H : GroupCode N, ∀ t, HausdorffSIN H t → WeightLE H t N.K →
    ∃ L : HostList N, SmallList L N.K ∧
      (∀ x y, N.mem x H.carrier → N.mem y H.carrier → x ≠ y →
        ∃ i, N.mem i L.index ∧ ∃ u d f, BiMetric (L.entry i) u d ∧
          WeightLE (L.entry i) u N.K ∧ Hom H (L.entry i) f ∧
          ContinuousOn N H.carrier t u f ∧ N.app f x ≠ N.app f y) ∧
      ∃ S : GroupCode N, S.Profile N.omegaTwo N.two ∧ HausdorffSIN S (N.power S.carrier) ∧
        WeightLE S (N.power S.carrier) N.K ∧ ∃ z, S.central z ∧ z ≠ S.id ∧ S.powerOne z N.two ∧
          (∀ i, N.mem i L.index → ∀ f, Hom S (L.entry i) f → N.app f z = (L.entry i).id) ∧
          ∀ f, Hom S H f → N.app f z = H.id

theorem central_test (om : CentralOmission M) (cont : M.Equinum (M.power M.omega) M.K) :
    CentralTest M := by
  intro H t hs w
  obtain ⟨L,size,sep⟩ := small_separating_family cont hs w
  obtain ⟨S,shape,z,hz,ne,two,kill⟩ :=
    om M.omega M.K M.omegaOne M.omegaTwo M.two ⟨M.omega_card,.inl rfl⟩
      M.laws.K_spec.1 cont M.fixed_cof (one_lt_K M) M.laws.omegaTwo_spec (.inl rfl) L size
  have ds := discreteSIN S
  refine ⟨L,size,sep,S,shape,⟨ds.toGroupTopology,ds.hausdorff,ds.sin⟩,
    discreteWeightLE S (guest_le shape.size),z,hz,ne,two,kill,?_⟩
  intro f hf
  by_contra n
  obtain ⟨i,hi,_,_,q,_,_,hq,_,apart⟩ := sep _ _ (hf.1.2 z hz.1).1 H.unit_mem n
  obtain ⟨r,hr,e⟩ := compose hf hq
  exact apart ((e z hz.1).symm.trans ((kill i hi r hr).trans hq.2.1.symm))

theorem CentralTest.negative (c : CentralTest M) : ¬ AllSINAtK M := by
  rintro ⟨H,t,h,w,u⟩
  obtain ⟨_,_,_,S,_,top,v,z,hz,ne,_,_,kill⟩ := c H t h w.1
  obtain ⟨f,e⟩ := u S _ top v
  exact ne (e.1.2 z S.id hz.1 S.unit_mem ((kill f e.1.1).trans e.1.1.2.1.symm))

/-- The exact §16.4.10 metric input is now equivalent to its second
field alone. This is an equivalence of the original types. -/
theorem metric_inputs_iff (N : ZFCModel.{0}) :
    MetricInputs N ↔ ∀ k, N.InfiniteCard k → N.mem N.omega k →
      ∃ H : GroupCode N, ∃ t e, BiMetric H t e ∧ WeightEq H t k ∧
        ∀ G : GroupCode N, ∀ s d, BiMetric G s d → WeightLE G s k →
          ∃ f, Hom G H f ∧ ∀ x y, N.mem x G.carrier → N.mem y G.carrier →
            ∀ q : Radius N, q.small d x y ↔ q.small e (N.app f x) (N.app f y) :=
  ⟨MetricInputs.isometricHost,fun host => ⟨SINMetric.original_sin_metrization,host⟩⟩

/-- No inputs about topology, forcing or auxiliary models. The two
remaining group statements refer just to the designated halves of E. -/
theorem on_extension (E : CohenExtension.{0})
    (m : MetricInputs E.ground) (om : CentralOmission E.extension) :
    Contrast E ∧ UniversalPower E.ground ∧ CentralTest E.extension ∧
      AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension ∧ Independent AllSINAtK := by
  have metrics := (metric_inputs_iff E.ground).mpr m.isometricHost
  have c := same_models E metrics.toSources (negativeSources_of_central _ om)
  have p := power_from_metric E.gch c.groundSIN
  have n := central_test om (extension_continuum E)
  exact ⟨c,p,n,p.universal,n.negative,⟨E.ground,p.universal⟩,⟨E.extension,n.negative⟩⟩

/-- The original V and the specified F are preserved. The internal
topology constructions specialize to the two actual models before
either missing group input is supplied. -/
theorem same_filter (V : ZFCModel.{0}) (cnt : CountableModel V) (g : V.GCH)
    (F : GenericFilter V) :
    ∃ (E : CohenExtension.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      E.relationNames ∧ E.Preserves ∧
      E.extension.Equinum (E.extension.power E.extension.omega) E.extension.K ∧
      (MetrizableSINAtK E.ground → UniversalPower E.ground) ∧
      (CentralOmission E.extension → CentralTest E.extension) ∧
      (MetricInputs E.ground → CentralOmission E.extension →
        Contrast E ∧ UniversalPower E.ground ∧ CentralTest E.extension ∧
        AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension ∧ Independent AllSINAtK) := by
  obtain ⟨E,e,hit,raw,pres,c⟩ :=
    CohenRealization.concrete_same_filter_preserved_continuum V cnt g F
  have hg : E.ground.GCH := e ▸ g
  exact ⟨E.cohen raw hg,e,hit,raw,pres,c,power_from_metric hg,fun om => central_test om c,
    on_extension _⟩

/-- The original consistency statement, strengthened to retain the
specified generic, the actual power and the central test. This still
requires GCH preparation and the two §16.4.10 group producers. -/
theorem prepared_comparison (prepare : GCHPreparation)
    (metrics : ∀ V : ZFCModel.{0}, V.GCH → MetricInputs V)
    (centralSource : ∀ V : ZFCModel.{0}, CentralOmission V) (h : ConZFC) :
    (∃ (V : ZFCModel.{0}) (_ : CountableModel V) (_ : V.GCH) (F : GenericFilter V)
        (E : CohenExtension.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
        E.relationNames ∧ Contrast E ∧ UniversalPower E.ground ∧ CentralTest E.extension ∧
        AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension) ∧ Independent AllSINAtK := by
  obtain ⟨V,cnt,g⟩ := prepare (Classical.choice h)
  obtain ⟨F⟩ := generic_exists cnt
  obtain ⟨E,e,hit,raw,_,_,_,_,applyTo⟩ := same_filter V cnt g F
  obtain ⟨c,p,n,a,b,i⟩ := applyTo (metrics _ E.gch) (centralSource _)
  exact ⟨⟨V,cnt,g,F,E,e,hit,raw,c,p,n,a,b⟩,i⟩

theorem concrete_comparison
    (constructible : ConZFC → Consistent (fun V => V.GCH))
    (metrics : ∀ V : ZFCModel.{0}, V.GCH → MetricInputs V)
    (centralSource : ∀ V : ZFCModel.{0}, CentralOmission V) (h : ConZFC) :
    (∃ E : CohenExtension.{0}, Contrast E ∧ AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension) ∧
      Independent AllSINAtK := by
  obtain ⟨⟨_,_,_,_,E,_,_,_,c,_,_,a,b⟩,i⟩ :=
    prepared_comparison (Hull.prepare constructible) metrics centralSource h
  exact ⟨⟨E,c,a,b⟩,i⟩

end IU16411
