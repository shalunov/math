import IURelativeClosedSelectorStock
import IUPositiveClosedCoreStock
import IUBigUnderOrbitOracleStock

namespace InvariantsUniversality.BorelCategory
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable {X : Type v} [MeasurableSpace X] [StandardBorelSpace X]
variable {Y : Type w} [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y] [Nonempty Y]

lemma posRelation_closed_metric_uniformization {P : Set (X×Y)} (hP : MeasurableSet P)
    (mact : Measurable (fun p : G×Y=>p.1 • p.2))
    (hOrbit : ∀ x y z,(x,y)∈P→(x,z)∈P→∃ g : G,g • y=z) :
    ∃ f : X→Y,Measurable f ∧ ∀ x,
      (∃ y,(x,y)∈positiveRelation (G:=G) P) ↔ (x,f x)∈positiveRelation (G:=G) P := by
  let R := positiveRelation (G:=G) P
  have hR : MeasurableSet R := positiveRelation_borel P hP mact
  by_cases hn : Nonempty R
  · let := hn
    let : StandardBorelSpace R := hR.standardBorel
    let m : MeasurableEmbedding (Subtype.val : R→X×Y) := MeasurableEmbedding.subtype_coe hR
    let := upgradeStandardBorel X
    let := upgradeStandardBorel Y
    let M₀ := upgradeStandardBorel (↑R)
    let : TopologicalSpace (↑R) := M₀.toTopologicalSpace
    let : PolishSpace (↑R) := M₀.toPolishSpace
    let : BorelSpace (↑R) := M₀.toBorelSpace
    obtain ⟨T,hT,hcont,hTP⟩ :=
      m.measurable.exists_continuous (t:=M₀.toTopologicalSpace)
    have hTB : @borel R T = (inferInstance : MeasurableSpace R) := by
      rw [eq_borel_upgradeStandardBorel R]
      exact borel_eq_borel_of_le hTP M₀.toPolishSpace hT
    let : TopologicalSpace R := T
    let : PolishSpace R := hTP
    let : BorelSpace R := ⟨hTB.symm⟩
    let := upgradeIsCompletelyMetrizable R
    obtain ⟨e,he⟩ := exists_dense_seq R
    let A : Set X := {x | ∃ y,(x,y)∈R}
    let d := Classical.choice (inferInstance : Nonempty Y)
    let a (x : X) : Y := if h : x∈A then h.choose else d
    have ha (x : X) (hx : x∈A) : (x,a x)∈R := by
      dsimp [a]
      rw [dite_eq_left hx]
      exact hx.choose_spec
    let φ (x : X) (g : G) : X×Y := (x,g • a x)
    let I (x : X) : SigmaSmall R := {
      small C := IsMeagre (φ x ⁻¹' (Subtype.val '' C))
      empty := by simp [IsMeagre]
      mono := fun {_ _} h hh=>hh.mono (preimage_mono (image_mono h))
      iUnion := fun C hC=>by
        rw [image_iUnion,preimage_iUnion]
        exact isMeagre_iUnion hC
    }
    have hbig (x : X) (hx : x∈A) : ¬(I x).small univ := by
      have hre : {g : G | φ x g∈P} ⊆ φ x ⁻¹' (Subtype.val '' (univ : Set R)) := by
        intro g hg
        have hBig : bigUnder (G:=G) P x (g • a x) :=
          (bigUnder_rebase P x (a x) g).mpr (ha x hx).2
        exact ⟨⟨φ x g,⟨hg,hBig⟩⟩,mem_univ _,rfl⟩
      exact fun h=>(ha x hx).2 (h.mono hre)
    let K (x : X) : Set R := positiveCore (I x)
    have hK (x : X) : IsClosed (K x) := positiveCore_closed (I x)
    have hNK (x : X) (hx : x∈A) : (K x).Nonempty := positiveCore_nonempty _ (hbig x hx)
    have hfirst : Continuous (fun z : R=>z.val.1) := continuous_fst.comp hcont
    have hkFib (x : X) : K x⊆{z : R | z.val.1=x} := by
      apply positiveCore_subset_closed
      · exact isClosed_eq hfirst continuous_const
      · change IsMeagre (φ x ⁻¹' (Subtype.val '' ({z : R | z.val.1=x}ᶜ)))
        have hempty : φ x ⁻¹' (Subtype.val '' ({z : R | z.val.1=x}ᶜ)) = ∅ := by
          ext g
          constructor
          · rintro ⟨z,hz,he⟩
            exact (hz (congrArg Prod.fst he)).elim
          · simp
        rw [hempty]
        exact (show IsMeagre (∅ : Set G) by simp [IsMeagre])
    let Q (n i : ℕ) : Set (X×Y) := Subtype.val '' Metric.ball (e i) (selectorRadius n)
    have hQ (n i : ℕ) : MeasurableSet (Q n i) :=
      m.measurableSet_image' Metric.isOpen_ball.measurableSet
    choose B hB hb using fun (n i : ℕ)=>relative_bigUnder_oracle hP mact hOrbit (hQ n i)
    have hTest (x : X) (hx : x∈A) (n i : ℕ) :
        x∈B n i ↔ (Metric.ball (e i) (selectorRadius n)∩K x).Nonempty :=
      (hb n i x (a x) (ha x hx)).trans
        (positiveCore_hits_iff (I x) Metric.isOpen_ball).symm
    obtain ⟨r,hr,hrA⟩ := relative_closed_selector A K (fun x _=>hK x) hNK B hB e he hTest
    refine ⟨fun x=>(r x).val.2,measurable_snd.comp (m.measurable.comp hr),fun x=>?_⟩
    constructor
    · intro hx
      have hx' := hkFib x (hrA x hx)
      have hr' : (r x).val.1=x := hx'
      have e' : (x,(r x).val.2) = (r x).val := Prod.ext hr'.symm rfl
      change (x,(r x).val.2) ∈ R
      rw [e']
      exact (r x).property
    · exact fun h=>⟨_,h⟩
  · let : IsEmpty R := not_nonempty_iff.mp hn
    exact ⟨fun _=>Classical.choice (inferInstance : Nonempty Y),measurable_const,fun x=>
      ⟨fun ⟨y,h⟩=>(isEmptyElim (⟨(x,y),h⟩ : R)),
        fun h=>isEmptyElim (⟨(x,_),h⟩ : R)⟩⟩

end
end InvariantsUniversality.BorelCategory

#print axioms InvariantsUniversality.BorelCategory.posRelation_closed_metric_uniformization
