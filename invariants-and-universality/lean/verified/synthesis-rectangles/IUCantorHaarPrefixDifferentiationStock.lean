import JPCube
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section
universe u v

variable {Ω : Type u} [m : MeasurableSpace Ω]

/-- An actual prefix observation. Its cells come from actual equality of
finite records, not a conditional expectation postulated on a space of rows. -/
structure PrefixObservations where
  code : ℕ→Type v
  read : (n : ℕ)→Ω→code n
  measurable : ∀ n, (⊤ : MeasurableSpace (code n)).comap (read n) ≤ m
  refine : ∀ i j, i≤j →
    (⊤ : MeasurableSpace (code i)).comap (read i) ≤ (⊤ : MeasurableSpace (code j)).comap (read j)
  full : m ≤ ⨆ n, (⊤ : MeasurableSpace (code n)).comap (read n)

namespace PrefixObservations

variable (P : PrefixObservations (Ω:=Ω))

def filt : Filtration ℕ m where
  seq n := (⊤ : MeasurableSpace (P.code n)).comap (P.read n)
  mono' i j h := P.refine i j h
  le' := P.measurable

theorem iSup_filt : (⨆ n,P.filt n)=m :=
  le_antisymm (iSup_le P.measurable) P.full

def cell (n : ℕ) (x : Ω) : Set Ω := (P.read n) ⁻¹' {P.read n x}

theorem cell_filt_measurable (n : ℕ) (x : Ω) : MeasurableSet[P.filt n] (P.cell n x) :=
  ⟨_,trivial,rfl⟩

theorem cell_measurable (n : ℕ) (x : Ω) : MeasurableSet (P.cell n x) :=
  P.filt.le _ _ (P.cell_filt_measurable n x)

def average (μ : Measure Ω) (f : Ω→ℝ) (n : ℕ) (x : Ω) : ℝ :=
  (∫ y in P.cell n x, f y ∂μ) / μ.real (P.cell n x)

def density (μ : Measure Ω) (B : Set Ω) (n : ℕ) (x : Ω) : ℝ :=
  μ.real (P.cell n x∩B) / μ.real (P.cell n x)

theorem average_condExp_eq (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω→ℝ)
    (hf : Integrable f μ) (n : ℕ) (x : Ω) (hPos : μ.real (P.cell n x)≠0) :
    (μ[f | P.filt n]) x=P.average μ f n x := by
  let _ : MeasurableSpace (P.code n) := ⊤
  have hEq (y : Ω) (hy : y∈P.cell n x) : (μ[f | P.filt n]) y=(μ[f | P.filt n]) x :=
    (stronglyMeasurable_condExp (m:=P.filt n) (μ:=μ) (f:=f)).factorsThrough hy
  have hs := P.cell_filt_measurable n x
  have h := setIntegral_condExp (P.filt.le n) hf hs
  rw [setIntegral_congr_fun (P.cell_measurable n x) hEq,setIntegral_const,smul_eq_mul] at h
  exact (eq_div_iff hPos).mpr ((mul_comm _ _).trans h)

theorem tendsto_average_ae (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω→ℝ)
    (hf : Integrable f μ) (mf : Measurable f)
    (hPos : ∀ n x,μ.real (P.cell n x)≠0) :
    ∀ᵐ x ∂μ,Tendsto (fun n=>P.average μ f n x) atTop (𝓝 (f x)) := by
  have hStrong : StronglyMeasurable[⨆ n,P.filt n] f := by
    rw [P.iSup_filt]
    exact mf.stronglyMeasurable
  have h := hf.tendsto_ae_condExp hStrong
  exact h.mono fun x hx=>by simpa only [P.average_condExp_eq μ f hf _ _ (hPos _ _)] using hx

theorem density_eq_average_indicator (μ : Measure Ω) (B : Set Ω) (mB : MeasurableSet B)
    (n : ℕ) (x : Ω) :
    P.density μ B n x = P.average μ (B.indicator (1 : Ω→ℝ)) n x := by
  unfold density average
  rw [integral_indicator_one mB]
  simp only [measureReal_def,Measure.restrict_apply mB,inter_comm]

theorem tendsto_density_ae (μ : Measure Ω) [IsFiniteMeasure μ] (B : Set Ω) (mB : MeasurableSet B)
    (hPos : ∀ n x,μ.real (P.cell n x)≠0) :
    ∀ᵐ x ∂μ,Tendsto (fun n=>P.density μ B n x) atTop (𝓝 (B.indicator (1 : Ω→ℝ) x)) := by
  have h := P.tendsto_average_ae μ (B.indicator (1 : Ω→ℝ))
    (integrable_const (1 : ℝ) |>.indicator mB) (measurable_const.indicator mB) hPos
  simpa only [P.density_eq_average_indicator μ B mB] using h

theorem measurable_density (μ : Measure Ω) [IsFiniteMeasure μ] (B : Set Ω) (mB : MeasurableSet B)
    (hPos : ∀ n x,μ.real (P.cell n x)≠0) (n : ℕ) :
    Measurable (P.density μ B n) := by
  have he : P.density μ B n = (μ[B.indicator (1 : Ω→ℝ) | P.filt n]) := by
    funext x
    exact (P.density_eq_average_indicator μ B mB n x).trans
      (P.average_condExp_eq μ _ (integrable_const (1 : ℝ) |>.indicator mB) n x (hPos n x)).symm
  rw [he]
  exact stronglyMeasurable_condExp.measurable.mono (P.filt.le n) le_rfl

#print axioms PrefixObservations.tendsto_density_ae
end PrefixObservations

abbrev Cantor := ℕ→Bool
abbrev BinaryWord (n : ℕ) := Fin n→Bool

def cantorPrefix (n : ℕ) (x : Cantor) : BinaryWord n := fun i=>x i

private theorem meas_of_top_comap {Ω κ β : Type*} [MeasurableSpace β]
    (r : Ω→κ) (f : κ→β) :
    @Measurable Ω β ((⊤ : MeasurableSpace κ).comap r) _ (f ∘ r) :=
  Measurable.of_comap_le (fun _ ⟨s,_,e⟩=>⟨f ⁻¹' s,trivial,e⟩)

private theorem top_comap_of_factors {Ω κ κ' : Type*} (r : Ω→κ) (q : Ω→κ')
    (h : ∃ f : κ'→κ,r=f ∘ q) :
    (⊤ : MeasurableSpace κ).comap r ≤ (⊤ : MeasurableSpace κ').comap q := by
  obtain ⟨f,rfl⟩ := h
  intro _ hs
  obtain ⟨s,_,e⟩ := hs
  exact ⟨f⁻¹' s,trivial,e⟩

private theorem cantorPrefix_measurable (n : ℕ) : Measurable (cantorPrefix n) :=
  measurable_pi_iff.mpr fun i=>measurable_pi_apply i.val

def cantorPrefixObservations : PrefixObservations (Ω:=Cantor) where
  code := BinaryWord
  read := cantorPrefix
  measurable n := (@measurable_iff_comap_le Cantor (BinaryWord n) _ ⊤ _).mp
    (fun _ _=>(cantorPrefix_measurable n) ((Set.to_countable _).measurableSet))
  refine i j h := top_comap_of_factors _ _
    ⟨(fun p k=>p ⟨k.val,k.isLt.trans_le h⟩),rfl⟩
  full := by
    have h : @Measurable Cantor Cantor (⨆ n, (⊤ : MeasurableSpace (BinaryWord n)).comap (cantorPrefix n))
        _ id := by
      refine (@measurable_pi_iff Cantor ℕ (fun _=>Bool)
        (⨆ n, (⊤ : MeasurableSpace (BinaryWord n)).comap (cantorPrefix n))
        (fun _=>inferInstance) id).mpr ?_
      intro i
      exact (meas_of_top_comap (cantorPrefix (i+1)) (fun p=>p ⟨i,Nat.lt_succ_self i⟩)).mono
        (le_iSup (fun n=>(⊤ : MeasurableSpace (BinaryWord n)).comap (cantorPrefix n)) (i+1)) le_rfl
    simpa only [MeasurableSpace.comap_id] using h.comap_le

def cantorPairPrefix (n : ℕ) (x : Cantor×Cantor) : BinaryWord n×BinaryWord n :=
  (cantorPrefix n x.1,cantorPrefix n x.2)

private theorem cantorPairPrefix_measurable (n : ℕ) : Measurable (cantorPairPrefix n) :=
  ((cantorPrefix_measurable n).comp measurable_fst).prodMk ((cantorPrefix_measurable n).comp measurable_snd)

def cantorPairPrefixObservations : PrefixObservations (Ω:=Cantor×Cantor) where
  code n := BinaryWord n×BinaryWord n
  read := cantorPairPrefix
  measurable n := (@measurable_iff_comap_le (Cantor×Cantor) (BinaryWord n×BinaryWord n) _ ⊤ _).mp
    (fun _ _=>(cantorPairPrefix_measurable n) ((Set.to_countable _).measurableSet))
  refine i j h := top_comap_of_factors _ _
    ⟨(fun p=>(fun k=>p.1 ⟨k.val,k.isLt.trans_le h⟩,fun k=>p.2 ⟨k.val,k.isLt.trans_le h⟩)),rfl⟩
  full := by
    let F (n : ℕ) := (⊤ : MeasurableSpace (BinaryWord n×BinaryWord n)).comap (cantorPairPrefix n)
    have h₁ : @Measurable (Cantor×Cantor) Cantor (⨆ n,F n) _ Prod.fst := by
      refine (@measurable_pi_iff (Cantor×Cantor) ℕ (fun _=>Bool) (⨆ n,F n)
        (fun _=>inferInstance) Prod.fst).mpr ?_
      intro i
      exact (meas_of_top_comap (cantorPairPrefix (i+1)) (fun p=>p.1 ⟨i,Nat.lt_succ_self i⟩)).mono
        (le_iSup F (i+1)) le_rfl
    have h₂ : @Measurable (Cantor×Cantor) Cantor (⨆ n,F n) _ Prod.snd := by
      refine (@measurable_pi_iff (Cantor×Cantor) ℕ (fun _=>Bool) (⨆ n,F n)
        (fun _=>inferInstance) Prod.snd).mpr ?_
      intro i
      exact (meas_of_top_comap (cantorPairPrefix (i+1)) (fun p=>p.2 ⟨i,Nat.lt_succ_self i⟩)).mono
        (le_iSup F (i+1)) le_rfl
    have h : @Measurable (Cantor×Cantor) (Cantor×Cantor) (⨆ n,F n) _ id := h₁.prodMk h₂
    simpa only [MeasurableSpace.comap_id] using h.comap_le

theorem cantorPrefixObservations_cell (n : ℕ) (x : Cantor) :
    cantorPrefixObservations.cell n x = PiNat.cylinder x n := by
  ext y
  exact ⟨fun h=>PiNat.mem_cylinder_iff.mpr fun i hi=>congrFun h ⟨i,hi⟩,
    fun h=>funext fun i=>PiNat.mem_cylinder_iff.mp h i i.isLt⟩

theorem cantorPairPrefixObservations_cell (n : ℕ) (x : Cantor×Cantor) :
    cantorPairPrefixObservations.cell n x=PiNat.cylinder x.1 n ×ˢ PiNat.cylinder x.2 n := by
  ext y
  rw [←cantorPrefixObservations_cell,←cantorPrefixObservations_cell]
  exact ⟨fun h=>⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h=>Prod.ext h.1 h.2⟩

open JPCube (fairHaar)

def cantorBitXor (a b : Bool) : Bool := if a then !b else b

private theorem cantorBitXor_move_iff :
    ∀ x t y : Bool, cantorBitXor (cantorBitXor x t) y=t ↔ y=x := by decide

theorem haar_cylinder_eq (n : ℕ) (a b : Cantor) :
    fairHaar (PiNat.cylinder a n)=fairHaar (PiNat.cylinder b n) := by
  let t : Cantor := fun i=>cantorBitXor (a i) (b i)
  let g (x : Cantor) : Cantor := fun i=>cantorBitXor (t i) (x i)
  have mg : Measurable g := measurable_pi_iff.mpr fun i=>
    (measurable_of_countable (cantorBitXor (t i))).comp (measurable_pi_apply i)
  have hEq : g ⁻¹' PiNat.cylinder b n = PiNat.cylinder a n := by
    ext x
    simp only [mem_preimage,PiNat.mem_cylinder_iff]
    exact forall_congr' fun i=>forall_congr' fun _=>cantorBitXor_move_iff (a i) (b i) (x i)
  rw [←hEq,←Measure.map_apply mg (PiNat.isOpen_cylinder (fun _=>Bool) b n).measurableSet]
  exact congrFun (congrArg DFunLike.coe (JPCube.fairHaar_translate t)) _

theorem haar_cylinder_ne_zero (n : ℕ) (x : Cantor) : fairHaar (PiNat.cylinder x n)≠0 := by
  intro h0
  let a (q : BinaryWord n) (i : ℕ) : Bool := if hi : i<n then q ⟨i,hi⟩ else false
  have h (q : BinaryWord n) : fairHaar (PiNat.cylinder (a q) n)=0 :=
    (haar_cylinder_eq n (a q) x).trans h0
  have cover : ⋃ q : BinaryWord n,PiNat.cylinder (a q) n = univ := by
    ext y
    constructor
    · intro _
      trivial
    · intro _
      refine mem_iUnion.mpr ⟨cantorPrefix n y,PiNat.mem_cylinder_iff.mpr fun i hi=>?_⟩
      simp [a,hi,cantorPrefix]
  have hm := measure_iUnion_le (μ:=fairHaar) (fun q : BinaryWord n=>PiNat.cylinder (a q) n)
  rw [cover] at hm
  simp [h] at hm

theorem haar_prefix_real_ne_zero (n : ℕ) (x : Cantor) :
    fairHaar.real (cantorPrefixObservations.cell n x)≠0 := by
  rw [cantorPrefixObservations_cell,measureReal_def]
  exact ENNReal.toReal_ne_zero.mpr ⟨haar_cylinder_ne_zero n x,measure_ne_top _ _⟩

theorem haar_pair_prefix_real_ne_zero (n : ℕ) (x : Cantor×Cantor) :
    (fairHaar.prod fairHaar).real (cantorPairPrefixObservations.cell n x)≠0 := by
  rw [cantorPairPrefixObservations_cell,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  exact mul_ne_zero (by
    rw [←measureReal_def,←cantorPrefixObservations_cell]
    exact haar_prefix_real_ne_zero n x.1) (by
    rw [←measureReal_def,←cantorPrefixObservations_cell]
    exact haar_prefix_real_ne_zero n x.2)

theorem haar_dyadic_density_ae (B : Set Cantor) (hB : MeasurableSet B) :
    ∀ᵐ x ∂fairHaar,Tendsto (fun n=>cantorPrefixObservations.density fairHaar B n x)
      atTop (𝓝 (B.indicator (1 : Cantor→ℝ) x)) :=
  cantorPrefixObservations.tendsto_density_ae fairHaar B hB haar_prefix_real_ne_zero

theorem haar_joint_dyadic_density_ae (B : Set (Cantor×Cantor)) (hB : MeasurableSet B) :
    ∀ᵐ x ∂fairHaar.prod fairHaar,
      Tendsto (fun n=>cantorPairPrefixObservations.density (fairHaar.prod fairHaar) B n x)
        atTop (𝓝 (B.indicator (1 : (Cantor×Cantor)→ℝ) x)) :=
  cantorPairPrefixObservations.tendsto_density_ae _ _ hB haar_pair_prefix_real_ne_zero

#print axioms haar_dyadic_density_ae
#print axioms haar_joint_dyadic_density_ae

end
end InvariantsUniversality.Chapter4.Eggleston
