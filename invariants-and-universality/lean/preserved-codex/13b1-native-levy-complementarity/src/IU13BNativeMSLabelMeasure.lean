import IU13BNativeMSFiniteSort

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem label_measure_object {X Y μ p : M.obj} (_pm : M.Map p X Y)
    (fil : PowerFilter M X μ) (scope : ∀ D, M.mem D μ → M.sub D X) :
    ∃ ν, (∀ D, M.mem D ν ↔ M.sub D Y ∧ LargePull M X μ p D) ∧
      MeasuresBy M X Y μ ν p := by
  obtain ⟨ν,prop⟩ := push_measure_object (M := M) X μ Y p
  refine ⟨ν,prop,fun D C dy ce => ?_⟩
  rw [prop, and_iff_right dy]
  constructor
  · intro c
    exact ⟨C,c,fun a ax => (ce a).trans (and_iff_right ax)⟩
  · rintro ⟨A,ha,rew⟩
    exact fil.2.2 _ _ ha
      (fun a aa => (ce _).mpr ⟨scope _ ha _ aa,(rew _ (scope _ ha _ aa)).mp aa⟩)
      (fun a aa => ((ce a).mp aa).1)

theorem finite_order_label_measure {k Q R i μ X f : M.obj}
    (fm : M.Map f Q i) (x : ∀ t, M.mem t X ↔ M.Map t i k)
    (fil : PowerFilter M X μ) (scope : PowerScope M i k μ)
    (inc : LargePred M μ (IncreasingWord M i))
    (ord : ∀ a b, M.mem a Q → M.mem b Q →
      M.atPair R a b → M.mem (M.app f a) (M.app f b)) :
    ∃ Y p ν, (∀ t, M.mem t Y ↔ M.Map t Q k) ∧ M.Map p X Y ∧
      (∀ t, M.mem t X → WordReindex M Q f t (M.app p t)) ∧
      (∀ D, M.mem D ν ↔ M.sub D Y ∧ LargePull M X μ p D) ∧
      MeasuresBy M X Y μ ν p ∧
      LargePred M ν (fun t => ∀ a b, M.mem a Q → M.mem b Q → M.atPair R a b →
        M.mem (M.app t a) (M.app t b)) := by
  obtain ⟨Y,y⟩ := M.map_space Q k
  obtain ⟨p,pm,read⟩ := word_reindex_relation fm x y
  obtain ⟨ν,hν,meas⟩ := label_measure_object pm fil (fun a ha t ht =>
    (x _).mpr (scope _ _ ha ht))
  obtain ⟨A,am,pA⟩ := inc
  obtain ⟨D,hD⟩ := M.cut Y (push A (M.env p))
    (fun s => ∃ t, M.mem t (s 1) ∧ M.atPair (s 2) t (s 0)) (by sets16410)
  change ∀ t, M.mem t D ↔ M.mem t Y ∧ ∃ a, M.mem a A ∧ M.atPair p a t at hD
  have hC : LargePull M X μ p D := by
    obtain ⟨C,hC⟩ := pull_rows (M := M) X p D
    have ca : M.sub A C := fun a aa => by
      have ax := (x _).mpr (scope _ _ am aa)
      exact (hC _).mpr ⟨ax,_,(pm.2 _ ax).2,(hD _).mpr ⟨(pm.2 _ ax).1,_,aa,(pm.2 _ ax).2⟩⟩
    have cm := fil.2.2 _ _ am ca (fun a ac => ((hC a).mp ac).1)
    exact ⟨C,cm,fun a ax => (hC a).trans (and_iff_right ax)⟩
  refine ⟨Y,p,ν,y,pm,read,hν,meas,
    D,(hν _).mpr ⟨fun t ht => ((hD t).mp ht).1,hC⟩,?_⟩
  intro t td a b aq bq ab
  obtain ⟨_,s,sa,st⟩ := (hD _).mp td
  have sx := (x _).mpr (scope _ _ am sa)
  rw [←map_at pm st,read _ sx _ aq,read _ sx _ bq]
  exact pA _ sa _ _ (fm.2 _ bq).1 (ord _ _ aq bq ab)

end IU13B1.Large
