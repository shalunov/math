import IUCompactFibreBranchWitnesses

open Set Function Filter MeasureTheory MeasurableSpace Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

theorem baire_countable_open_basis :
    ∃ V : ℕ→Set BaireTape,(∀ n,IsOpen (V n)) ∧ IsTopologicalBasis (range V) := by
  obtain ⟨e,he⟩ := exists_surjective_nat (List ℕ)
  refine ⟨bairePrefixCell∘e,fun n=>(bairePrefixCell_clopen (e n)).2,?_⟩
  convert PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>ℕ) using 1
  ext A
  constructor
  · rintro ⟨n,rfl⟩
    obtain ⟨b,hb⟩ := (show (bairePrefixCell (e n)).Nonempty from by
      induction e n with
      | nil => exact ⟨fun _=>0,rfl⟩
      | cons v u ih =>
        obtain ⟨b,h⟩ := ih
        refine ⟨Function.update b u.length v,?_⟩
        change naturalPath (Function.update b u.length v) (v::u).length=v::u
        rw [List.length_cons]
        change Function.update b u.length v u.length ::
          naturalPath (Function.update b u.length v) u.length=v::u
        rw [Function.update_self]
        have ep : Function.update b u.length v ∈ PiNat.cylinder b u.length :=
          PiNat.mem_cylinder_iff.mpr (fun i hi=>Function.update_of_ne (ne_of_lt hi) v b)
        rw [naturalPath_of_prefix ep]
        exact congrArg (v::·) h)
    have eq : naturalPath b (e n).length=e n := hb
    change bairePrefixCell (e n)∈_
    exact ⟨b,(e n).length,by rw [← bairePrefixCell_at_path,eq]⟩
  · rintro ⟨b,n,rfl⟩
    obtain ⟨k,hk⟩ := he (naturalPath b n)
    exact ⟨k,by change bairePrefixCell (e k)=PiNat.cylinder b n; rw [hk,bairePrefixCell_at_path]⟩

/-- Ordinary Saint-Raymond separation on real-coded compact factors.
Pointwise sigma-compact separators are premises, not a chosen Borel
decomposition. The resulting compact field pieces are simultaneously
Borel, and all avoid the entire forbidden set. -/
theorem cantor_sigmaCompact_fibre_separation {P Q : Set (Cantor×Cantor)}
    (aP : AnalyticSet P) (aQ : AnalyticSet Q)
    (sides : ∀ x,∃ S : Set Cantor,IsSigmaCompact S ∧
      fibreSection P x⊆S ∧ Disjoint S (fibreSection Q x)) :
    BorelCompactFibreCover P Q := by
  rw [AnalyticSet] at aP aQ
  rcases aP with rfl|⟨f,cf,rf⟩
  · exact BorelCompactFibreCover.empty Q
  rcases aQ with rfl|⟨g,cg,rg⟩
  · let : PolishSpace Bool :=
      ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
        (show Injective Bool.toNat by decide)).polishSpace
    let : PolishSpace Cantor := PolishSpace.mk
    obtain ⟨D,d,dis⟩ := compact_fibre_separation (show AnalyticSet P by rw [AnalyticSet]; exact Or.inr ⟨f,cf,rf⟩)
      (analyticSet_empty : AnalyticSet (∅ : Set (Cantor×Cantor))) (fun _=>disjoint_empty _)
    exact ⟨fun _=>D,fun _ hx=>mem_iUnion.mpr ⟨0,d hx⟩,fun _=>dis⟩
  have dis : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro ⟨x,y⟩ hy hz
    obtain ⟨S,_,inc,avoid⟩ := sides x
    exact Set.disjoint_left.mp avoid (inc hy) hz
  rw [← rf,← rg] at dis sides ⊢
  obtain ⟨V,oV,basis⟩ := baire_countable_open_basis
  have ended : ∃ a : CountableRank,fibreDerivativeStage f (range g) V a.val=∅ := by
    by_contra! h
    obtain ⟨x,k,ck,pos,neg⟩ := same_fibre_cantor_test_of_nonextinction cf cg dis basis h
    obtain ⟨S,sigma,inc,avoid⟩ := sides x
    exact no_sigmaCompact_separator_of_cantor_test ck pos neg sigma inc avoid
  obtain ⟨a,ha⟩ := ended
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  let : PolishSpace BaireTape := PolishSpace.mk
  exact compact_fibre_cover_of_derivative_extinct cf (show AnalyticSet (range g) by rw [AnalyticSet]; exact Or.inr ⟨g,cg,rfl⟩)
    oV a.property ha

theorem ordinary_cantor_compact_decomposition {P : Set (Cantor×Cantor)}
    (mP : MeasurableSet P) (sP : ∀ x,IsSigmaCompact (fibreSection P x)) :
    ∃ D : ℕ→ClopenLayerField Cantor,(⋃ n,(D n).graph)=P := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  obtain ⟨D,inc,dis⟩ := cantor_sigmaCompact_fibre_separation mP.analyticSet mP.compl.analyticSet
    (fun x=>⟨fibreSection P x,sP x,Subset.rfl,disjoint_compl_right⟩)
  exact ⟨D,(iUnion_subset (fun n=>disjoint_compl_left_iff_subset.mp (dis n))).antisymm inc⟩
  -- The first inclusion is literal graph coverage, not just projection.

end InvariantsUniversality.CountableNovikov
