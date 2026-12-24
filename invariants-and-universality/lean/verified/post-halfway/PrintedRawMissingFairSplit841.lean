import PrintedRawDyadicLotteryI844

open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.MissingMass
noncomputable section

def split (r : Tape) : Tape×Tape := (fun n=>r (2*n),fun n=>r (2*n+1))

def join (rs : Tape×Tape) : Tape := fun i=>
  if i%2=0 then rs.1 (i/2) else rs.2 (i/2)

theorem split_join (rs : Tape×Tape) : split (join rs)=rs := by
  apply Prod.ext <;> funext n
  · change (if (2*n)%2=0 then rs.1 ((2*n)/2) else rs.2 ((2*n)/2))=rs.1 n
    rw [ite_eq_left (by omega),show (2*n)/2=n by omega]
  · change (if (2*n+1)%2=0 then rs.1 ((2*n+1)/2) else rs.2 ((2*n+1)/2))=rs.2 n
    rw [ite_eq_right (by omega),show (2*n+1)/2=n by omega]

theorem join_split (r : Tape) : join (split r)=r := by
  funext i
  change (if i%2=0 then r (2*(i/2)) else r (2*(i/2)+1))=r i
  by_cases h : i%2=0
  · rw [ite_eq_left h,show 2*(i/2)=i by omega]
  · rw [ite_eq_right h,show 2*(i/2)+1=i by omega]

theorem split_continuous : Continuous split :=
  (continuous_pi (fun n=>continuous_apply (2*n))).prodMk
    (continuous_pi (fun n=>continuous_apply (2*n+1)))

theorem join_continuous : Continuous join := by
  refine continuous_pi (fun n=>?_ )
  change Continuous (fun p : Tape×Tape => if n%2=0 then p.1 (n/2) else p.2 (n/2))
  by_cases h : n%2=0
  · simp only [h, ite_true]
    exact (continuous_apply (n/2) : Continuous (fun r : Tape=>r (n/2))).comp
      (continuous_fst : Continuous (Prod.fst : Tape×Tape→Tape))
  · simp only [h, ite_false]
    exact (continuous_apply (n/2) : Continuous (fun r : Tape=>r (n/2))).comp
      (continuous_snd : Continuous (Prod.snd : Tape×Tape→Tape))

def splitHomeomorph : Tape≃ₜ(Tape×Tape) :=
  ⟨⟨split,join,join_split,split_join⟩,split_continuous,join_continuous⟩

theorem bitCylinder_center (r : Tape) (n : ℕ) :
    bitCylinder (fun i : Fin n=>r i)=PiNat.cylinder r n := by
  ext t
  exact ⟨fun h=>PiNat.mem_cylinder_iff.mpr fun i hi=>h ⟨i,hi⟩,
    fun h i=>PiNat.mem_cylinder_iff.mp h _ i.isLt⟩

def equalLengthRectangles : Set (Set (Tape×Tape)) :=
  {V | ∃ (n : ℕ) (a b : Fin n→Bool),V=bitCylinder a×ˢbitCylinder b}

theorem equalLengthRectangles_basis : IsTopologicalBasis equalLengthRectangles := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨n,a,b,rfl⟩
    exact (bitCylinder_isClopen _).2.prod (bitCylinder_isClopen _).2
  · intro z V hz ho
    obtain ⟨U,W,ou,mu,ow,mw,sub⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds hz)
    obtain ⟨i,_,hu⟩ := InvariantsUniversality.JPCube.exists_prefix ou mu 0
    obtain ⟨j,_,hw⟩ := InvariantsUniversality.JPCube.exists_prefix ow mw 0
    let n := max i j
    refine ⟨bitCylinder (fun k : Fin n=>z.1 k)×ˢbitCylinder (fun k : Fin n=>z.2 k),
      ⟨n,_,_,rfl⟩,⟨fun _=>rfl,fun _=>rfl⟩,?_⟩
    rw [bitCylinder_center,bitCylinder_center]
    exact fun _ h=>sub ⟨hu (PiNat.cylinder_anti z.1 (le_max_left _ _) h.1),
      hw (PiNat.cylinder_anti z.2 (le_max_right _ _) h.2)⟩

theorem bitCylinder_of_mem {n : ℕ} {a : Fin n→Bool} {r : Tape}
    (h : r∈bitCylinder a) : bitCylinder a=PiNat.cylinder r n := by
  have e : a=(fun i : Fin n=>r i) := funext (fun i=>(h i).symm)
  rw [e,bitCylinder_center]

theorem pair_cylinder_nested {n m : ℕ} (le : n≤m) (z : Tape×Tape)
    {a b : Fin n→Bool} {c d : Fin m→Bool}
    (h : z∈bitCylinder a×ˢbitCylinder b) (h' : z∈bitCylinder c×ˢbitCylinder d) :
    bitCylinder c×ˢbitCylinder d⊆bitCylinder a×ˢbitCylinder b := by
  rw [bitCylinder_of_mem h.1,bitCylinder_of_mem h.2,bitCylinder_of_mem h'.1,bitCylinder_of_mem h'.2]
  exact fun _ hz=>⟨PiNat.cylinder_anti z.1 le hz.1,PiNat.cylinder_anti z.2 le hz.2⟩

theorem equalLengthRectangles_pi : IsPiSystem equalLengthRectangles := by
  rintro _ ⟨n,a,b,rfl⟩ _ ⟨m,c,d,rfl⟩ ⟨z,h,h'⟩
  rcases le_total n m with le|le
  · rw [inter_eq_right.mpr (pair_cylinder_nested le z h h')]
    exact ⟨m,c,d,rfl⟩
  · rw [inter_eq_left.mpr (pair_cylinder_nested le z h' h)]
    exact ⟨n,a,b,rfl⟩

def interleaveWord {n : ℕ} (a b : Fin n→Bool) (i : Fin (n+n)) : Bool :=
  if h : i.val%2=0 then a ⟨i.val/2,by have hi := i.isLt; omega⟩
  else b ⟨i.val/2,by have hi := i.isLt; omega⟩

theorem split_rectangle_preimage {n : ℕ} (a b : Fin n→Bool) :
    split ⁻¹' (bitCylinder a×ˢbitCylinder b)=bitCylinder (interleaveWord a b) := by
  ext r
  change ((∀ i : Fin n,r (2*i.val)=a i) ∧ ∀ i : Fin n,r (2*i.val+1)=b i) ↔
    ∀ i : Fin (n+n),r i=interleaveWord a b i
  constructor
  · rintro ⟨ha,hb⟩ i
    have hi := i.isLt
    by_cases h : i.val%2=0
    · simp only [interleaveWord,dite_eq_left h]
      have eq : 2*(i.val/2)=i.val := by omega
      simpa only [eq] using ha ⟨i.val/2,by omega⟩
    · simp only [interleaveWord,dite_eq_right h]
      have eq : 2*(i.val/2)+1=i.val := by omega
      simpa only [eq] using hb ⟨i.val/2,by omega⟩
  · intro h
    constructor <;> intro i
    · have hi := i.isLt
      have e := h ⟨2*i.val,by omega⟩
      change r (2*i.val)=interleaveWord a b _ at e
      simp only [interleaveWord,dite_eq_left (show (2*i.val)%2=0 by omega)] at e
      have eq : (⟨(2*i.val)/2, by omega⟩ : Fin n)=i := Fin.ext (by dsimp;omega)
      rwa [eq] at e
    · have hi := i.isLt
      have e := h ⟨2*i.val+1,by omega⟩
      change r (2*i.val+1)=interleaveWord a b _ at e
      simp only [interleaveWord,dite_eq_right (show ¬(2*i.val+1)%2=0 by omega)] at e
      have eq : (⟨(2*i.val+1)/2, by omega⟩ : Fin n)=i := Fin.ext (by dsimp;omega)
      rwa [eq] at e

theorem split_fair_independent : fairHaar.map split=fairPair := by
  apply MeasureTheory.ext_of_generate_finite equalLengthRectangles
    ((BorelSpace.measurable_eq : (inferInstance : MeasurableSpace (Tape×Tape))=borel _).trans
      equalLengthRectangles_basis.borel_eq_generateFrom) equalLengthRectangles_pi
  · rintro _ ⟨n,a,b,rfl⟩
    rw [Measure.map_apply split_continuous.measurable
      ((bitCylinder_isClopen a).1.measurableSet.prod (bitCylinder_isClopen b).1.measurableSet),
      split_rectangle_preimage,Measure.prod_prod]
    simp only [bitCylinder,originalFairPrefix844,pow_add]
    exact ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  · rw [Measure.map_apply split_continuous.measurable MeasurableSet.univ,preimage_univ,measure_univ,
      measure_univ]

theorem split_measurePreserving : MeasurePreserving split fairHaar fairPair :=
  ⟨split_continuous.measurable,split_fair_independent⟩

/-- The raw budget-game schema on the identity map, which is a concrete
instance of ordinary AD for arbitrary terminal subsets of the raw tape. -/
abbrev RawTapeDeterminacy :=
  RawTraceBudgetDetermined (fun r : Tape=>(r : QuotientCarrier Tape))

theorem rawTapeDet_trace (ad : RawTapeDeterminacy) {Y : Type*} (q : Tape→QuotientCarrier Y) :
    RawTraceBudgetDetermined q := by
  intro ρ hρ B v hv h₁
  exact ad ρ hρ (q ⁻¹' B) v hv h₁

theorem rawTapeDet_nullMeasurable (ad : RawTapeDeterminacy) (ρ : Measure Tape) [IsFiniteMeasure ρ]
    (S : Set Tape) : NullMeasurableSet S ρ :=
  rawTraceCompletion_from_concrete_budget_determinacy _ ad ρ inferInstance S

theorem rawTapeDet_prod_nullMeasurable (ad : RawTapeDeterminacy) (ρ : Measure (Tape×Tape))
    [IsFiniteMeasure ρ] (S : Set (Tape×Tape)) : NullMeasurableSet S ρ := by
  let μ := ρ.map join
  have hμ : MeasurePreserving join ρ μ := ⟨join_continuous.measurable,rfl⟩
  have hs := rawTapeDet_nullMeasurable ad μ (split⁻¹' S)
  have he := hs.preimage hμ.quasiMeasurePreserving
  rw [preimage_preimage] at he
  change NullMeasurableSet ((split∘join)⁻¹' S) ρ at he
  rwa [show split∘join=id from funext split_join,preimage_id] at he

theorem rawTapeDet_aemeasurable (ad : RawTapeDeterminacy) {D : Type*} [MeasurableSpace D]
    [MeasurableSpace.CountablyGenerated D] (ρ : Measure Tape) [IsFiniteMeasure ρ]
    (f : Tape→D) : AEMeasurable f ρ :=
  NullMeasurable.aemeasurable (fun A _=>rawTapeDet_nullMeasurable ad ρ (f⁻¹' A))

theorem rawTapeDet_prod_aemeasurable (ad : RawTapeDeterminacy) {D : Type*} [MeasurableSpace D]
    [MeasurableSpace.CountablyGenerated D] (ρ : Measure (Tape×Tape)) [IsFiniteMeasure ρ]
    (f : Tape×Tape→D) : AEMeasurable f ρ :=
  NullMeasurable.aemeasurable (fun A _=>rawTapeDet_prod_nullMeasurable ad ρ (f⁻¹' A))

#print axioms split_fair_independent
#print axioms rawTapeDet_prod_nullMeasurable
end
end InvariantsUniversality.Chapter8.MissingMass
