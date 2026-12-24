import IUMarkedOrbitAnalyticReaderStock
import IUMarkedOrbitAtomCodesStock
import IUMarkedExhaustionNormalizeStock

namespace InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction
open Set Filter Function Topology TopologicalSpace MeasureTheory
open MarkedRoster (Base Row)
open scoped Classical Topology
noncomputable section
universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Kechris--Louveau 4.2: no Borel reduction of E1 to an orbit
of a Borel action of an arbitrary Polish group. The orbit relation
itself need not be Borel. -/
theorem eOne_not_borel_polish_orbit {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MulAction G Y] (mact : Measurable (fun p : G×Y=>p.1 • p.2)) :
    ¬ BorelRed EOne (fun y z : Y=>∃ g : G,g • y=z) := by
  rintro ⟨f,mf,hf⟩
  let := upgradeStandardBorel Y
  let : PolishSpace Matrix := PolishSpace.mk
  let S : Set (Y×G×Matrix) := {p | p.2.1 • f p.2.2=p.1}
  have mF : Measurable (fun p : Y×G×Matrix=>p.2.1 • f p.2.2) :=
    mact.comp ((measurable_fst.comp measurable_snd).prodMk (mf.comp (measurable_snd.comp measurable_snd)))
  have mS : MeasurableSet S := measurableSet_eq_fun mF measurable_fst
  have aS : AnalyticSet S := mS.analyticSet
  let x₀ : Matrix := fun _ _=>false
  have hn : S.Nonempty := ⟨(f x₀,1,x₀),by simp [S]⟩
  have hE : S≠∅ := hn.ne_empty
  rw [AnalyticSet] at aS
  obtain ⟨sur,cSur,hSur⟩ := aS.resolve_left hE
  let head (u : ℕ→ℕ) := (sur u).1
  let pick (y : Y) : Matrix := (sur (firstRead head y)).2.2
  have cHead : Continuous head := continuous_fst.comp cSur
  have head_live (x : Matrix) (g : G) : g • f x∈range head := by
    have hm : (g • f x,g,x)∈range sur := hSur.symm ▸ (show (g • f x,g,x)∈S from rfl)
    obtain ⟨u,hu⟩ := hm
    exact ⟨u,congrArg Prod.fst hu⟩
  have picked (y : Y) (hy : y∈range head) : ∃ g : G,g • f (pick y)=y := by
    let u := firstRead head y
    have hLive : sur u ∈ S := hSur ▸ mem_range_self u
    have e : (sur u).1=y := firstRead_correct cHead hy
    exact ⟨(sur u).2.1,(show (sur u).2.1 • f ((sur u).2.2)=(sur u).1 from hLive).trans e⟩
  let read (p : Matrix×G) : Matrix := pick (p.2 • f p.1)
  have mInput : Measurable (fun p : Matrix×G=>p.2 • f p.1) :=
    mact.comp (measurable_snd.prodMk (mf.comp measurable_fst))
  have hBP (i j : ℕ) (b : Bool) : BaireMeasurableSet {p | read p i j=b} := by
    let U : Set (ℕ→ℕ) := {a | (sur a).2.2 i j=b}
    have hc : Continuous (fun a=>(sur a).2.2 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_snd.comp (continuous_snd.comp cSur)))
    have oU : IsOpen U := (isOpen_discrete {b}).preimage hc
    exact firstRead_baire_borel_pullback cHead mInput oU
  have hSelf (x : Matrix) (g : G) : EOne x (read (x,g)) := by
    obtain ⟨h,hh⟩ := picked (g • f x) (head_live x g)
    apply (hf x (read (x,g))).mpr
    refine ⟨h⁻¹*g,?_⟩
    change (h⁻¹*g) • f x=f (pick (g • f x))
    calc
      (h⁻¹*g) • f x = h⁻¹ • (g • f x) := mul_smul _ _ _
      _ = h⁻¹ • (h • f (pick (g • f x))) := congrArg (fun y : Y=>h⁻¹ • y) hh.symm
      _ = f (pick (g • f x)) := inv_smul_smul _ _
  have hAtoms (x y : Matrix) (hxy : EOne x y) : tailAtoms read x=tailAtoms read y := by
    obtain ⟨s,hs⟩ := (hf x y).mp hxy
    ext t
    change (∃ n : ℕ,¬IsMeagre {g : G | zeroPrefix n (read (x,g))=t}) ↔
      (∃ n : ℕ,¬IsMeagre {g : G | zeroPrefix n (read (y,g))=t})
    apply exists_congr
    intro n
    have e : {g : G | zeroPrefix n (read (y,g))=t} =
        (Homeomorph.mulRight s) ⁻¹' {g : G | zeroPrefix n (read (x,g))=t} := by
      ext g
      change zeroPrefix n (pick (g • f y))=t ↔ zeroPrefix n (pick ((g*s) • f x))=t
      rw [←hs,mul_smul]
    rw [e,isMeagre_preimage_homeo_iff]
  exact orbitReader_obstruction hBP hSelf hAtoms

theorem idealHead_not_eOne_of_rawExhaustion (M : Submeasure.RawSubmeasure) (I : BorelNatIdeal)
    (hI : ∀ s : Set ℕ,I.small s ↔ M.Exh s) :
    ¬ BorelRed EOne (IdealHead I) := by
  let m := Submeasure.regularize M
  let : PolishSpace Row := polishRoster
  let : PolishSpace Base := PolishSpace.mk
  let : BorelSpace Base := (inferInstance : BorelSpace (ℕ→Row))
  let : MeasurableSpace (ExhaustionRoster.CLI m) := borel _
  let : BorelSpace (ExhaustionRoster.CLI m) := ⟨rfl⟩
  have mAct : Measurable (fun p : ExhaustionRoster.CLI m×Base=>p.1 • p.2) := continuous_smul.measurable
  have hRep : ∀ s : Set ℕ,I.small s↔m.Exh s :=
    fun s=>(hI s).trans (Submeasure.regularize_preserves_exh M s).symm
  rintro ⟨f,mf,hf⟩
  apply eOne_not_borel_polish_orbit mAct
  exact ⟨f,mf,fun x y=>(hf x y).trans (ExhaustionRoster.exhaustionOrbit_iff m I hRep _ _)⟩

end
end InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction

#print axioms InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction.eOne_not_borel_polish_orbit
#print axioms InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction.idealHead_not_eOne_of_rawExhaustion
