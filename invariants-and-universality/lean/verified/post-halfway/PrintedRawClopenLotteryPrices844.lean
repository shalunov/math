import PrintedClassBoundingFull843
import QuotaDual
import Mathlib.Topology.Algebra.Indicator

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.ClassHitTests
noncomputable section

abbrev ClopenCode := Finset Word

def ClopenCode.carrier (C : ClopenCode) : Set Tape := ⋃ p∈C,rawCylinder p

theorem ClopenCode.carrier_mem {C : ClopenCode} {x : Tape} :
    x∈C.carrier ↔ ∃ p∈C,x∈rawCylinder p := by
  simp [ClopenCode.carrier]

theorem ClopenCode.carrier_clopen (C : ClopenCode) : IsClopen C.carrier := by
  refine ⟨?_ ,isOpen_iUnion (fun _=>isOpen_iUnion (fun _=>rawCylinder_open _))⟩
  exact C.finite_toSet.isClosed_biUnion (fun p _=>rawCylinder_closed p)

theorem exists_clopenCode (U : Set Tape) (hU : IsClopen U) :
    ∃ C : ClopenCode,C.carrier=U := by
  classical
  let P := {p : Word // rawCylinder p⊆U}
  have hcov : U⊆⋃ p : P,rawCylinder p.val := by
    intro x hx
    obtain ⟨n,_,h⟩ := InvariantsUniversality.JPCube.exists_prefix hU.2 hx 0
    let p : P := ⟨tapePrefix x n,by simpa only [rawCylinder_at] using h⟩
    exact mem_iUnion.mpr ⟨p,by simp [p,rawCylinder]⟩
  obtain ⟨d,hd⟩ := hU.1.isCompact.elim_finite_subcover
    (fun p : P=>rawCylinder p.val) (fun p=>rawCylinder_open p.val) hcov
  refine ⟨d.image Subtype.val,Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨p,hp,hm⟩ := ClopenCode.carrier_mem.mp hx
    obtain ⟨p',_,rfl⟩ := Finset.mem_image.mp hp
    exact p'.property hm
  · intro x hx
    obtain ⟨p,hp,hm⟩ := mem_iUnion₂.mp (hd hx)
    exact ClopenCode.carrier_mem.mpr ⟨p.val,Finset.mem_image.mpr ⟨p,hp,rfl⟩,hm⟩

def compactCylinderCode (K : Set Tape) (n : ℕ) : ClopenCode := by
  classical
  exact (finiteReports n).filter (fun p=>(rawCylinder p∩K).Nonempty)

theorem tapePrefix_mem_finiteReports (x : Tape) (n : ℕ) :
    tapePrefix x n∈finiteReports n :=
  Finset.mem_image.mpr ⟨fun i=>x i,Finset.mem_univ _,rfl⟩

theorem compactCylinderCode_mem (K : Set Tape) (n : ℕ) (x : Tape) :
    x∈(compactCylinderCode K n).carrier ↔ ∃ y∈K,tapePrefix x n=tapePrefix y n := by
  constructor
  · intro h
    obtain ⟨p,hp,hx⟩ := ClopenCode.carrier_mem.mp h
    simp only [compactCylinderCode,Finset.mem_filter] at hp
    obtain ⟨hpn,hK⟩ := hp
    obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hpn
    have len : p.length=n := hf ▸ List.length_ofFn
    obtain ⟨y,hy,hm⟩ := hK
    have hx' : tapePrefix x p.length=p := hx
    have hy' : tapePrefix y p.length=p := hy
    rw [len] at hx' hy'
    exact ⟨y,hm,hx'.trans hy'.symm⟩
  · rintro ⟨y,hy,h⟩
    have e : y∈rawCylinder (tapePrefix y n) := by simp [rawCylinder]
    refine ClopenCode.carrier_mem.mpr ⟨tapePrefix y n,?_,?_⟩
    · classical
      simp only [compactCylinderCode,Finset.mem_filter]
      exact ⟨tapePrefix_mem_finiteReports y n,⟨y,e,hy⟩⟩
    · simpa only [rawCylinder,mem_ofPred_eq,prefix_length] using h

theorem compactCylinderCode_cover (K : Set Tape) (n : ℕ) :
    K⊆(compactCylinderCode K n).carrier :=
  fun x hx=>(compactCylinderCode_mem K n x).mpr ⟨x,hx,rfl⟩

theorem exists_compactCylinderCode_miss {K : Set Tape} (hK : IsCompact K) {x : Tape} (hx : x∉K) :
    ∃ n,x∉(compactCylinderCode K n).carrier := by
  obtain ⟨n,_,h⟩ := InvariantsUniversality.JPCube.exists_prefix hK.isClosed.isOpen_compl
    (show x∈Kᶜ from hx) 0
  refine ⟨n,?_⟩
  intro hr
  obtain ⟨y,hy,he⟩ := (compactCylinderCode_mem K n x).mp hr
  have hm : y∈rawCylinder (tapePrefix x n) := by
    simpa only [rawCylinder,mem_ofPred_eq,prefix_length] using he.symm
  rw [rawCylinder_at] at hm
  exact h hm hy

def avoidingDomain (K : ℕ→Set Tape) : Set Tape := (⋃ i,K i)ᶜ

def compactSeparationRead (K : ℕ→Set Tape) (hK : ∀ i,IsCompact (K i))
    (x : avoidingDomain K) (i : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_compactCylinderCode_miss (hK i)
    (show x.val∉K i from fun h=>x.property (mem_iUnion.mpr ⟨i,h⟩)))

theorem compactSeparationRead_misses (K : ℕ→Set Tape) (hK : ∀ i,IsCompact (K i))
    (x : avoidingDomain K) (i : ℕ) :
    x.val∉(compactCylinderCode (K i) (compactSeparationRead K hK x i)).carrier := by
  classical
  unfold compactSeparationRead
  exact Nat.find_spec (exists_compactCylinderCode_miss (hK i)
    (show x.val∉K i from fun hm=>x.property (mem_iUnion.mpr ⟨i,hm⟩)))

theorem compactSeparationRead_le (K : ℕ→Set Tape) (hK : ∀ i,IsCompact (K i))
    (x : avoidingDomain K) (i n : ℕ) (h : x.val∉(compactCylinderCode (K i) n).carrier) :
    compactSeparationRead K hK x i≤n := by
  classical
  unfold compactSeparationRead
  exact Nat.find_min' _ h

theorem compactSeparationRead_antimiss (K : ℕ→Set Tape) (hK : ∀ i,IsCompact (K i))
    (x : avoidingDomain K) (i n : ℕ) (hn : compactSeparationRead K hK x i≤n) :
    x.val∉(compactCylinderCode (K i) n).carrier := by
  intro h
  apply compactSeparationRead_misses K hK x i
  obtain ⟨y,hy,he⟩ := (compactCylinderCode_mem (K i) n _).mp h
  refine (compactCylinderCode_mem (K i) _ _).mpr ⟨y,hy,?_⟩
  have et := seqPrefix_take x.val _ n hn
  have ey := seqPrefix_take y _ n hn
  exact et.symm.trans ((congrArg (List.take (compactSeparationRead K hK x i)) he).trans ey)

theorem compactSeparationRead_continuous (K : ℕ→Set Tape) (hK : ∀ i,IsCompact (K i)) :
    Continuous (compactSeparationRead K hK) := by
  refine continuous_pi (fun i=>continuous_iff_continuousAt.mpr (fun x=>?_))
  let n := compactSeparationRead K hK x i
  let U : Set (avoidingDomain K) := Subtype.val ⁻¹' rawCylinder (tapePrefix x.val n)
  have hU : IsOpen U := (rawCylinder_open _).preimage continuous_subtype_val
  have xm : x∈U := by simp [U,rawCylinder]
  have ev : ∀ᶠ y in 𝓝 x,(fun _ : avoidingDomain K=>n) y=compactSeparationRead K hK y i :=
    mem_of_superset (hU.mem_nhds xm) (fun y hy=>by
      have ey : tapePrefix y.val n=tapePrefix x.val n := by
        simpa only [U,mem_preimage,rawCylinder,mem_ofPred_eq,prefix_length] using hy
      have agree (m : ℕ) (hm : m≤n) :
          y.val∈(compactCylinderCode (K i) m).carrier↔
            x.val∈(compactCylinderCode (K i) m).carrier := by
        have e₁ := seqPrefix_take y.val m n hm
        have e₂ := seqPrefix_take x.val m n hm
        have e : tapePrefix y.val m=tapePrefix x.val m := e₁.symm.trans ((congrArg (List.take m) ey).trans e₂)
        simp only [compactCylinderCode_mem,e]
      change n=compactSeparationRead K hK y i
      apply le_antisymm
      · by_contra! h
        have H := compactSeparationRead_misses K hK y i
        have ret := (agree _ h.le).not.mp H
        exact (not_le_of_gt h) (compactSeparationRead_le K hK x i _ ret)
      · apply compactSeparationRead_le K hK y i
        exact (agree n le_rfl).not.mpr (compactSeparationRead_misses K hK x i))
  exact tendsto_const_nhds.congr' ev


open InvariantsUniversality.Transport.Quotas

def clopenMissRead (C : ClopenCode) (ρ : ProbabilityMeasure Tape) : ℝ :=
  (ρ : Measure Tape).real C.carrierᶜ

theorem clopenMissRead_continuous (C : ClopenCode) : Continuous (clopenMissRead C) := by
  let f : C(Tape,ℝ) := ⟨C.carrierᶜ.indicator 1,
    C.carrier_clopen.compl.continuous_indicator (continuous_const (y:=(1:ℝ)))⟩
  have h := ProbabilityMeasure.continuous_integral_continuousMap f
  convert h using 1
  ext ρ
  change (ρ : Measure Tape).real C.carrierᶜ = ∫ x,
    C.carrierᶜ.indicator (1 : Tape→ℝ) x ∂(ρ : Measure Tape)
  exact (integral_indicator_one C.carrier_clopen.1.measurableSet.compl).symm

def convexTapeProbability (μ ν : ProbabilityMeasure Tape) (a b : ℝ) (ha : 0≤a)
    (hb : 0≤b) (hab : a+b=1) : ProbabilityMeasure Tape := by
  refine ⟨ENNReal.ofReal a • (μ : Measure Tape)+ENNReal.ofReal b • (ν : Measure Tape),⟨?_⟩⟩
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [←ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]

theorem clopenMissRead_mix (C : ClopenCode) (μ ν : ProbabilityMeasure Tape) (a b : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    clopenMissRead C (convexTapeProbability μ ν a b ha hb hab)=
      a*clopenMissRead C μ+b*clopenMissRead C ν := by
  have hμ : (ENNReal.ofReal a • (μ : Measure Tape)) C.carrierᶜ≠∞ := by
    simp only [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hν : (ENNReal.ofReal b • (ν : Measure Tape)) C.carrierᶜ≠∞ := by
    simp only [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  unfold clopenMissRead
  change (ENNReal.ofReal a • (μ : Measure Tape)+ENNReal.ofReal b • (ν : Measure Tape)).real
    C.carrierᶜ=_
  rw [measureReal_add_apply hμ hν]
  simp only [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]

def pointTapeProbability (x : Tape) : ProbabilityMeasure Tape :=
  ⟨Measure.dirac x,Measure.dirac.isProbabilityMeasure⟩

def bitMiss (C : ClopenCode) (x : Tape) : ℝ := by
  classical
  exact if x∈C.carrier then 0 else 1

theorem clopenMissRead_dirac (C : ClopenCode) (x : Tape) :
    clopenMissRead C (pointTapeProbability x)=bitMiss C x := by
  classical
  have h := Measure.dirac_apply' x C.carrier_clopen.1.measurableSet.compl
  change ((Measure.dirac x) C.carrierᶜ).toReal=_
  rw [h]
  by_cases hx : x∈C.carrier
  · simp [bitMiss,hx]
  · simp [bitMiss,hx]

theorem quotaWeight_const_mass {J : Type*} (r : J→₀ℚ) (a : ℝ) :
    quotaWeight r (fun _=>a)=((quotaMass r : ℚ):ℝ)*a := by
  unfold quotaWeight quotaMass Finsupp.sum
  simp only [Rat.smul_def,Rat.cast_sum,Finset.sum_mul]

/-- If no original fair-tape probability simultaneously rejects all of the
excluded clopen proposals, one finite rational lottery over those actual
proposals misses every point with a uniform strict margin. -/
theorem clopen_compact_price_or_rational_lottery (P : Set ClopenCode) (ε : ℝ) :
    (∃ ρ : ProbabilityMeasure Tape,∀ j : P, ε≤clopenMissRead j.val ρ) ∨
    (∃ r : P→₀ℚ, (∀ j,0≤r j) ∧ quotaMass r=1 ∧
      ∃ b < ε,∀ x,quotaWeight r (fun j=>bitMiss j.val x)≤b) := by
  classical
  by_cases hfeas : ∃ ρ : ProbabilityMeasure Tape,∀ j : P, ε≤clopenMissRead j.val ρ
  · exact Or.inl hfeas
  right
  let f (C : P) (ρ : ProbabilityMeasure Tape) := clopenMissRead C.val ρ
  have hg (C) : UpperSemicontinuous (f C) := (clopenMissRead_continuous C.val).upperSemicontinuous
  have mix : JointQuotaMix f := by
    intro x y a b ha hb hab
    exact ⟨convexTapeProbability x y a b ha hb hab,fun j=>(clopenMissRead_mix j.val x y a b ha hb hab).symm.le⟩
  have neq : ¬(∀ r : P→₀ℚ,(∀ j,0≤r j)→quotaMass r=1→
      quotaWeight r (fun _=>ε)≤quotaSupport (fun ρ=>quotaWeight r (fun j=>f j ρ))) :=
    fun h=>hfeas ((compact_quotas_iff_rational_support_tests f (fun _=>ε) hg mix).mpr h)
  push Not at neq
  obtain ⟨r,hr,hs,hn⟩ := neq
  let b := quotaSupport (fun ρ=>quotaWeight r (fun j=>f j ρ))
  have hb : b<ε := by
    rw [quotaWeight_const_mass,hs,Rat.cast_one,one_mul] at hn
    exact hn
  obtain ⟨_,_,maximum⟩ := quotaSupport_attained _ (quotaWeight_usc f hg r hr)
  exact ⟨r,hr,hs,b,hb,fun x=>by
    simpa only [f,clopenMissRead_dirac] using maximum (pointTapeProbability x)⟩


abbrev DyadicOffer := Σ m : ℕ,(Fin m→Bool)→ClopenCode

def dyadicMissRead (L : DyadicOffer) (x : Tape) : ℝ :=
  (∑ w : Fin L.1→Bool,bitMiss (L.2 w) x)/(2:ℝ)^L.1

theorem bitMiss_nonneg (C : ClopenCode) (x : Tape) : 0≤bitMiss C x := by
  classical
  by_cases h : x∈C.carrier <;> simp [bitMiss,h]

theorem bitMiss_le_one (C : ClopenCode) (x : Tape) : bitMiss C x≤1 := by
  classical
  by_cases h : x∈C.carrier <;> simp [bitMiss,h]

/-- One rational probability vector with uniform strict slack yields one
literal finite-bit lottery supported only on those clopen proposals. -/
theorem dyadic_offer_of_rational_slack (P : Set ClopenCode) (ε b : ℝ)
    (r : P→₀ℚ) (hr : ∀ j,0≤r j) (hs : quotaMass r=1) (hb : b<ε)
    (h : ∀ x,quotaWeight r (fun j=>bitMiss j.val x)≤b) :
    ∃ L : DyadicOffer,(∀ w,L.2 w∈P) ∧ ∀ x,dyadicMissRead L x<ε := by
  classical
  let I := ↥r.support
  let w (i : I) : ℝ := (r i.val : ℚ)
  have w0 (i) : 0≤w i := Rat.cast_nonneg.mpr (hr i.val)
  have sw : (∑ i : I,w i)=1 := by
    have e := congrArg (fun a : ℚ=>(a:ℝ)) hs
    calc
      (∑ i : I,w i) = ∑ j ∈ r.support, (r j:ℝ) := Finset.sum_coe_sort r.support (fun j : P=>(r j:ℝ))
      _ = 1 := by simpa only [quotaMass,Finsupp.sum,Rat.cast_sum,Rat.cast_one] using e
  have hI : Nonempty I := by
    have n : r.support.Nonempty := by
      by_contra! hn
      simp [quotaMass,Finsupp.sum,hn] at hs
    exact n.to_subtype
  let i₀ : I := Classical.choice hI
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((Fintype.card I : ℝ)/(ε-b))
    (show (1:ℝ)<2 by norm_num)
  let d : ℕ := 2^m
  have dcast : (d : ℝ)=(2:ℝ)^m := by simp [d]
  have dp : 0<(d : ℝ) := by rw [dcast]; positivity
  have sm : (Fintype.card I : ℝ)<(ε-b)*(d:ℝ) := by
    rw [dcast,mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hb)).mp hm
  let count₀ (i : I) : ℕ := ⌊(d:ℝ)*w i⌋₊
  let s₀ : ℕ := ∑ i,count₀ i
  have hfloor (i : I) : (count₀ i : ℝ)≤(d:ℝ)*w i :=
    Nat.floor_le (mul_nonneg dp.le (w0 i))
  have s₀le : s₀≤d := by
    have eq : (∑ i : I,(count₀ i : ℝ))≤d := by
      calc
        (∑ i : I,(count₀ i : ℝ))≤∑ i : I,(d:ℝ)*w i := Finset.sum_le_sum (fun i _=>hfloor i)
        _ = (d:ℝ) := by rw [←Finset.mul_sum,sw,mul_one]
    exact_mod_cast (by simpa only [s₀,Nat.cast_sum] using eq : (s₀ : ℝ)≤(d:ℝ))
  let rest := d-s₀
  have rest_cast : (rest:ℝ)=(d:ℝ)-(s₀:ℝ) := Nat.cast_sub s₀le
  have hrest : (rest : ℝ)≤Fintype.card I := by
    have eq : (d : ℝ)≤(s₀:ℝ)+(Fintype.card I:ℝ) := by
      calc
        (d:ℝ) = ∑ i : I,(d:ℝ)*w i := by rw [←Finset.mul_sum,sw,mul_one]
        _ ≤ ∑ i : I,((count₀ i:ℝ)+1) :=
          Finset.sum_le_sum (fun i _=>(Nat.lt_floor_add_one ((d:ℝ)*w i)).le)
        _ = (s₀:ℝ)+(Fintype.card I:ℝ) := by simp [s₀,Finset.sum_add_distrib]
    linarith
  let count₁ (i : I) := count₀ i+(if i=i₀ then rest else 0)
  have s₁ : (∑ i,count₁ i)=d := by
    have pad : (∑ i : I, if i=i₀ then rest else 0)=rest := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    rw [show (∑ i,count₁ i)=s₀+(∑ i : I,if i=i₀ then rest else 0) from Finset.sum_add_distrib,pad]
    exact Nat.add_sub_of_le s₀le
  let e : (Fin m→Bool)≃(Σ i : I,Fin (count₁ i)) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_sigma]
    simp only [Fintype.card_fin,s₁]
    rfl)
  let L : DyadicOffer := ⟨m,fun u=>(e u).1.val.val⟩
  refine ⟨L,fun u=>(e u).1.val.property,?_⟩
  intro x
  let f (i : I) := bitMiss i.val.val x
  have hq : (∑ i : I,w i*f i)≤b := by
    calc
      (∑ i : I,w i*f i) = ∑ j ∈ r.support,(r j:ℝ)*bitMiss j.val x := Finset.sum_coe_sort r.support (fun j : P=>(r j:ℝ)*bitMiss j.val x)
      _ ≤ b := by simpa only [quotaWeight,Finsupp.sum,Rat.smul_def] using h x
  have hOld : (∑ i : I,(count₀ i:ℝ)*f i)≤(d:ℝ)*b := by
    calc
      (∑ i : I,(count₀ i:ℝ)*f i) ≤ ∑ i : I,((d:ℝ)*w i)*f i :=
        Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hfloor i) (bitMiss_nonneg _ _))
      _ = (d:ℝ)*(∑ i : I,w i*f i) := by simp only [Finset.mul_sum,mul_assoc]
      _ ≤ (d:ℝ)*b := mul_le_mul_of_nonneg_left hq dp.le
  have he : (∑ u : Fin m→Bool,bitMiss (L.2 u) x)=∑ i : I,(count₁ i:ℝ)*f i := by
    calc
      (∑ u : Fin m→Bool,bitMiss (L.2 u) x) = ∑ z : (Σ i : I,Fin (count₁ i)), f z.1 :=
        Fintype.sum_equiv e _ _ (fun _=>rfl)
      _ = _ := by rw [Fintype.sum_sigma]; simp [nsmul_eq_mul]
  have extra : (∑ i : I,((if i=i₀ then rest else 0):ℕ)*f i)≤(rest:ℝ) := by
    calc
      (∑ i : I,((if i=i₀ then rest else 0):ℕ)*f i) =
          ∑ i : I,if i=i₀ then (rest:ℝ)*f i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i=i₀ <;> simp [h]
      _ = (rest:ℝ)*f i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      _ ≤ (rest:ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) (bitMiss_le_one _ _)
  change (∑ u : Fin m→Bool,bitMiss (L.2 u) x)/(2:ℝ)^m<ε
  rw [he,←dcast]
  apply (div_lt_iff₀ dp).2
  simp only [count₁,Nat.cast_add,add_mul,Finset.sum_add_distrib]
  rw [sub_mul,mul_comm ε (d:ℝ),mul_comm b (d:ℝ)] at sm
  linarith

theorem clopen_compact_price_or_dyadic_offer (P : Set ClopenCode) (ε : ℝ) :
    (∃ ρ : ProbabilityMeasure Tape,∀ j : P, ε≤clopenMissRead j.val ρ) ∨
    (∃ L : DyadicOffer,(∀ w,L.2 w∈P) ∧ ∀ x,dyadicMissRead L x<ε) := by
  rcases clopen_compact_price_or_rational_lottery P ε with h|h
  · exact Or.inl h
  obtain ⟨r,hr,hs,b,hb,hw⟩ := h
  exact Or.inr (dyadic_offer_of_rational_slack P ε b r hr hs hb hw)


#print axioms compactSeparationRead_continuous
#print axioms clopen_compact_price_or_rational_lottery
#print axioms clopen_compact_price_or_dyadic_offer
end
end InvariantsUniversality.Chapter8.ClassHitTests
