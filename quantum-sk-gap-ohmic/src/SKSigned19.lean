module

public import SKChosen19
public import SKR102PositiveGenericMarkAdmissible

@[expose] public section


noncomputable section
open Set MeasureTheory Topology Filter Micro WardSpectral
open scoped Classical ENNReal
namespace SK.Slab19
open SKPressureContact
local instance onepos : Fact (0<(1:ℝ)) := ⟨one_pos⟩
set_option maxHeartbeats 430000
variable {Γ β u w : ℝ} {K Y : Kern}

def SignedCircle (Y : Kern) : Prop :=
  ∃ F : C(R102UnitCircle,ℝ), (∀ t,F (-t)=F t) ∧ (∀ t,|F t|≤1) ∧
    (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y

theorem signed_generic (hg : 0≤Γ) (hb : 0<β)
    (phase : R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb K)
    (opt : Y∈optimizerSet β (physicalF Γ β) K) : SignedCircle Y := by
  obtain ⟨A,_,F,uniq,_,e,d,_,_,_,b,_⟩ := signed_selection hg hb phase
  rw [uniq Y opt]
  refine ⟨F,e,?_,d⟩
  intro t
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective t
  simpa only [lag,mul_div_cancel_left₀ _ hb.ne'] using b (β*t)


end SK.Slab19
end

noncomputable section
open Set MeasureTheory Topology Filter ProbabilityTheory Micro WardSpectral
open scoped Classical ENNReal RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
variable {Γ β u w ε δ : ℝ} {D : Kern} {C : ℝ→ℝ}

theorem actual_reflection (hg : 0≤Γ) (hb : 0<β) :
    R102OriginalSummableOscillatorReflectionInput Γ hb :=
  fun a f ha hf hs =>
    r102_clone_actual_summable_oscillator_finite_reflection hg hb a f ha hf hs

theorem actual_small (hg : 0<Γ) (hb : 0<β)
    (hu : 0<u) (hw : 0<w) (he : 0<ε) (hd : u<δ) :
    Nonempty (R102SmallPositiveGenericProbe (Γ:=Γ) hb u w ε δ) :=
  r102_small_positive_generic_probe actual_anchored hg hb
    (actual_reflection hg.le hb) hu hw he hd

/-- Extract without re-choosing the mark. In particular ε here is the
requested tolerance, and need not be small enough for the slope. -/
theorem sample_of_native (hg : 0<Γ) (hb : 0<β)
    (g : R102SmallPositiveGenericProbe (Γ:=Γ) hb u w ε δ) :
    ∃ s : Sampled hg hb u w ε, s.L=g.L := by
  let K := u • probeMark hb w+g.L
  obtain ⟨M,ρ,m,t⟩ := clone_original_retained_extract hg.le hb Nat.succ
    (fun _=>0) (fun _=>K) lastSpin (cloneMarkJumpCost Γ β 0 K) (fun _=>le_rfl)
  exact ⟨⟨g.L,g.aux,g.phase,g.positiveClock,g.half_reflection,M,m,ρ,t⟩,rfl⟩

/-- Original positive family at the literal canonical budget. The
mass bound is on the external clock only. The signed optimizer and
the last-spin law have precisely this external mark. -/
theorem actual_small_family (hg : 0<Γ) (hb : 0<β)
    (ref : RayClock β C D 1) (χ1 : (∫ t in 0..β,C t)<1) :
    let χ := ∫ t in 0..β,C t
    let δ := (1-χ)^2/(χ*(β*(2/β^2))+1)
    ∀ w>0,∀ᶠ u : ℝ in 𝓝[>] 0,∀ ε>0,
      ∃ (g : R102SmallPositiveGenericProbe (Γ:=Γ) hb u w ε δ) (s : Sampled hg hb u w ε),
        s.L = g.L ∧ χ*(∫ t in 0..β,g.external t)<(1-χ)^2 ∧
        ∃ Y∈optimizerSet β (physicalF Γ β) s.mark, SignedCircle Y ∧
          diagonalTube Γ β s.mark Y ∧
          ∀ x∈s.ρ.toMeasure.support,∀ j,x.1 (j,j)=Y := by
  intro χ δ w hw
  filter_upwards [r102_small_positive_generic_probe_family actual_anchored hg hb
    (actual_reflection hg.le hb) ref χ1 w hw] with u h ε he
  obtain ⟨g,small⟩ := h ε he
  obtain ⟨s,e⟩ := sample_of_native hg hb g
  obtain ⟨Y,y,uniq,_,_,tube,_⟩ := s.phase
  refine ⟨g,s,e,small,Y,y,signed_generic hg.le hb s.phase y,tube,?_⟩
  intro x hx j
  exact uniq _ (r102_original_retained_marked_support_optimizer hg.le hb s.mark _
    s.volumes (fun l=>lastSpin (s.M l)) s.weak hx j)

end SK.Slab19
end

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical RealInnerProductSpace

namespace SK

/-- Use the *already chosen* actual positive generic family. Marked
Selection supplies its actual unique phase and exact original positive
oscillator half reflection at each same chosen mark. Retained-law
proofs need not apply to another L with the same tolerance. After the
same-X cap, the native price/current proof supplies the exact secant. -/
theorem r102_pass17_printed_secant_of_chosen_positive_generic_family
    {Γ β δ : ℝ} (hg : 0 < Γ) (hb : 0 < β) {C : ℝ → ℝ} {D : Kern}
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (family : ∀ w>0, ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ ε>0,
      ∃ s : R102SmallPositiveGenericProbe (Γ:=Γ) hb u w ε δ,
        let K := u • probeMark hb w+s.L
        positiveClock K ∧ R102SameXPrimalLawInputs hg hb K) :
    SecantUpper Γ hb D := by
  let P := fun K : Kern => positiveClock K ∧ R102SameXPrimalLawInputs hg hb K
  have selected := r102_attach_on_chosen_positive_generic_family (Γ:=Γ) (hb:=hb) P family
  apply r102_pass17_printed_secant_of_actual_primal_family hg hb ref base χ1 d
  intro w hw
  filter_upwards [selected w hw] with u f ε he
  obtain ⟨L,hL,phase,hRP,hK,law⟩ := f ε he
  exact ⟨L,hL,phase,hK,hRP,law⟩

end SK

end

noncomputable section
open Set MeasureTheory Topology Filter ProbabilityTheory Micro WardSpectral
open scoped Classical ENNReal RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
variable {Γ β u w ε : ℝ} {D : Kern} {C : ℝ→ℝ}

/-- Use the budget of the oscillator series that is actually present.
The requested tolerance ε can be arbitrarily large. The attachment
estimate uses the true external integral, with no loss from ε. -/
theorem comparison_at_nominal_tolerance (hg : 0<Γ) (hb : 0<β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t)<1) (hu : 0<u)
    (g : R102SmallPositiveGenericProbe (Γ:=Γ) hb u w ε
      ((1-(∫ t in 0..β,C t))^2/((∫ t in 0..β,C t)*(β*(2/β^2))+1)))
    (s : Sampled hg hb u w ε) (e : s.L=g.L)
    (static : RayPhysicalStatic Γ β s.mark)
    {j : ℕ} (thermal : R102PrimalMarkedThermalWords (Γ:=Γ) hb s.mark s.ρ j) :
    let χ := ∫ t in 0..β,C t
    ∀ Y∈optimizerSet β (physicalF Γ β) s.mark,
      β*‖Y-D‖^2 ≤ χ*(∫ t in 0..β,g.external t)/(1-χ) ∧
      ∃ (ν : ProbabilityMeasure ↥Band) (z : ↥Band),
        AdmissibleTop hb Y ν.toMeasure z ∧
        continuumPrice Γ β (shiftedMark (β^2/4) s.mark Y) ν.toMeasure =
          physicalF Γ β (shiftedMark (β^2/4) s.mark Y) ∧ z.val=0 := by
  intro χ Y y
  have χ0 : 0≤χ := intervalIntegral.integral_nonneg hb.le (fun t _=>(ref.bound t).1)
  have d : 0<χ*(β*(2/β^2))+1 := by positivity
  have sm := r102_small_probe_external_mass g χ0
    (show (χ*(β*(2/β^2))+1)*((1-χ)^2/(χ*(β*(2/β^2))+1)) ≤ (1-χ)^2 from
      (mul_div_cancel₀ _ d.ne').le) hu
  have c : RayClock β g.external ((2/β^2) • s.mark) (2/β^2*(u+g.auxBudget)) := by
    rw [Sampled.mark,e]
    exact g.external_clock
  obtain ⟨Z,z,center⟩ := s.center static thermal
  obtain ⟨_,_,uniq,_⟩ := s.phase
  rw [(uniq Y y).trans (uniq Z z).symm]
  refine ⟨ray_total_mark_bound hg hb ref base χ1 z center c sm,?_⟩
  obtain ⟨H,ν,q,h,l,r,price,floor⟩ := center
  have p := ray_admissible hg.le hb z h l r floor
  exact ⟨ν,q,p,price,(ray_same_law_slope hg hb ref base χ1 z p price h c floor sm).2.2.2.2⟩

end SK.Slab19
end

noncomputable section
open Set MeasureTheory Topology Filter Micro WardSpectral
open scoped Classical ENNReal
namespace SK.Slab19
open SKPressureContact
set_option maxHeartbeats 150000
local instance onePosT : Fact (0<(1:ℝ)) := ⟨one_pos⟩
variable {Γ β u w : ℝ} {K Y : Kern}

abbrev PairCircle := R102UnitCircle × R102UnitCircle

theorem stationary_translation (H : C(PairCircle,ℝ)) (F : ℕ → C(R102UnitCircle,ℝ))
    (conv : ∀ᵐ x : PairCircle ∂volume,Tendsto (fun n=>F n (x.2-x.1)) atTop (𝓝 (H x)))
    (t : R102UnitCircle) (x : PairCircle) : H ((t,t)+x)=H x := by
  have hc : Continuous (fun y : PairCircle=>H ((t,t)+y)) :=
    H.continuous.comp (continuous_const.add continuous_id)
  refine congrFun ((Continuous.ae_eq_iff_eq volume hc H.continuous).mp ?_) x
  have v := measurePreserving_add_left (volume : Measure R102UnitCircle) t
  have a := (v.prod v).quasiMeasurePreserving.ae conv
  filter_upwards [conv,a] with y hy ht
  refine tendsto_nhds_unique ?_ hy
  refine ht.congr fun n=>?_
  change F n (t+y.2-(t+y.1))=F n (y.2-y.1)
  rw [add_sub_add_left_eq_sub]

theorem signed_of_torus_limit (H : C(PairCircle,ℝ)) (sym : ∀ x y,H (x,y)=H (y,x))
    (rep : (fun v:ℝ×ℝ=>H ((v.1:R102UnitCircle),(v.2:R102UnitCircle)))=ᵐ[clock2] Y)
    (F : ℕ → C(R102UnitCircle,ℝ)) (b : ∀ n t,|F n t|≤1)
    (conv : ∀ᵐ x : PairCircle ∂volume,Tendsto (fun n=>F n (x.2-x.1)) atTop (𝓝 (H x))) :
    SignedCircle Y := by
  have unit : (fun x : PairCircle=>min |H x| 1)=(fun x=>|H x|) := by
    apply (Continuous.ae_eq_iff_eq volume (H.continuous.abs.min continuous_const)
      H.continuous.abs).mp
    filter_upwards [conv] with x hx
    exact min_eq_left (le_of_tendsto hx.abs (Eventually.of_forall fun n=>b n (x.2-x.1)))
  have factor (x y : R102UnitCircle) : H (0,y-x)=H (x,y) := by
    have e := stationary_translation H F conv (-x) (x,y)
    change H (-x+x,-x+y)=H (x,y) at e
    rwa [neg_add_cancel,neg_add_eq_sub] at e
  refine ⟨⟨fun t=>H (0,t),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_,
    fun t=> min_eq_left_iff.mp (congrFun unit (0,t)),?_⟩
  · intro t
    change H (0,-t)=H (0,t)
    simpa only [zero_sub] using (factor t 0).trans (sym t 0)
  · filter_upwards [rep] with x hx
    exact (factor (x.1:R102UnitCircle) (x.2:R102UnitCircle)).trans hx

theorem lift_torus_limit (H : C(PairCircle,ℝ)) (F : ℕ→C(R102UnitCircle,ℝ))
    (l : ∀ᵐ x : ℝ×ℝ ∂clock2, Tendsto
      (fun n=>F n ((x.2:R102UnitCircle)-(x.1:R102UnitCircle))) atTop
      (𝓝 (H ((x.1:R102UnitCircle),(x.2:R102UnitCircle))))) :
    ∀ᵐ x : PairCircle ∂volume,Tendsto (fun n=>F n (x.2-x.1)) atTop (𝓝 (H x)) := by
  have mk : MeasurePreserving (fun t : ℝ=>(t:R102UnitCircle)) clock volume := by
    simpa only [clock,zero_add] using AddCircle.measurePreserving_mk 1 0
  let A (n : ℕ) (x : PairCircle) := F n (x.2-x.1)-H x
  have C (n) : Continuous (A n) := ((F n).continuous.comp
    (continuous_snd.sub continuous_fst)).sub H.continuous
  have m : MeasurableSet {x | Tendsto (fun n=>A n x) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 (0:ℝ)) (f:=A) (fun n=>(C n).measurable)
  have a : ∀ᵐ x : PairCircle ∂volume,Tendsto (fun n=>A n x) atTop (𝓝 0) := by
    have e : Measure.map (fun x:ℝ×ℝ=>((x.1:R102UnitCircle),(x.2:R102UnitCircle)))
        clock2 = (volume : Measure PairCircle) := (mk.prod mk).map_eq
    rw [←e]
    apply (ae_map_iff (mk.prod mk).measurable.aemeasurable m).mpr
    exact l.mono fun _ h=>tendsto_sub_nhds_zero_iff.mpr h
  exact a.mono fun _ h=>tendsto_sub_nhds_zero_iff.mp h

/-- The continuous torus representative of the limit is invariant under
each simultaneous translation. The null sets need not be uniform in t. -/
theorem signed_closed (hg : 0≤Γ) (hb : 0<β)
    (opt : Y∈optimizerSet β (physicalF Γ β) K)
    {V : ℕ→Kern} (p : Tendsto V atTop (𝓝 Y))
    (v : ∀ n,SignedCircle (V n)) : SignedCircle Y := by
  choose F _e b f using v
  obtain ⟨H,sym,rep⟩ := r102_original_genuine_marked_optimizer_continuous_torus hg hb opt
  obtain ⟨φ,_,lim⟩ := (tendstoInMeasure_of_tendsto_Lp p).exists_seq_tendsto_ae
  refine signed_of_torus_limit H sym rep (fun n=>F (φ n)) (fun n=>b (φ n))
    (lift_torus_limit H _ ?_)
  filter_upwards [lim,ae_all_iff.mpr f,rep] with x hx fx rx
  rw [rx]
  exact hx.congr fun n=>(fx (φ n)).symm

end SK.Slab19
end

noncomputable section
open Set MeasureTheory Topology Filter ProbabilityTheory Micro WardSpectral
open scoped Classical ENNReal RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
variable {Γ β u w : ℝ} {D : Kern}

/-- The auxiliary family is removed after concentration at each fixed
mark. The retained diagonal assertion concerns every support point of
the actual weak law chosen at that same mark. -/
def Released (hg : 0<Γ) (hb : 0<β) (u w : ℝ) (Y : Kern) : Prop :=
  Y∈optimizerSet β (physicalF Γ β) (u • probeMark hb w) ∧ SignedCircle Y ∧
  ∃ (r : ℕ→ℝ) (s : ∀ j,Sampled hg hb u w (r j)) (V : ℕ→Kern),
    Tendsto r atTop (𝓝 0) ∧ Tendsto (fun j=>(s j).L) atTop (𝓝 0) ∧
    Tendsto V atTop (𝓝 Y) ∧
    ∀ j, 0<r j ∧ r j ≤ 1/((j:ℝ)+1) ∧ V j ∈optimizerSet β (physicalF Γ β) (s j).mark ∧
      diagonalTube Γ β (s j).mark (V j) ∧
      Tendsto (fun n=>physicalPressure n Γ β (s j).mark) atTop
        (𝓝 (envelope β (physicalF Γ β) (s j).mark)) ∧
      ∀ x∈(s j).ρ.toMeasure.support,∀ l,x.1 (l,l)=V j

theorem fixed_release (hg : 0<Γ) (hb : 0<β) (hu : 0<u) (hw : 0<w) :
    ∃ Y,Released hg hb u w Y := by
  let r := fun n : ℕ=>1/((n:ℝ)+1)
  have h (n) : 0<r n := by unfold r;positivity
  have t : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let s := fun n=>sample hg hb hu hw (h n)
  let K := u • probeMark hb w
  have l : Tendsto (fun j=>(s j).L) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
        (fun _=>norm_nonneg _) (fun j=>(s j).harm.1.le))
  choose V opt uniq _deriv _stat tube _corr using fun j=>(s j).phase
  obtain ⟨Y,φ,m,p,y,_⟩ := r102_original_remove_generic_mark_fixed hg.le hb K (V:=V) l opt
  refine ⟨Y,y,signed_closed hg.le hb y p (fun j=>signed_generic hg.le hb
    (s (φ j)).phase (opt _)),r ∘ φ,fun j=>s (φ j),V ∘ φ,t.comp m.tendsto_atTop,
      l.comp m.tendsto_atTop,p,?_⟩
  intro j
  let a := s (φ j)
  refine ⟨h _,one_div_le_one_div_of_le (by positivity) (add_le_add_left (by exact_mod_cast m.id_le j) _),opt _,tube _,marked_pressure_limit hg.le hb (physicalF_exact hg.le hb) _,?_⟩
  intro x hx k
  exact uniq _ _ (r102_original_retained_marked_support_optimizer hg.le hb a.mark _
    a.volumes (fun l=>lastSpin (a.M l)) a.weak hx k)

/-- The zero-mark exposed reading is obtained through genuine generic
phases, then through true pure positive marks. The maximizing unmarked
contact need not be the canonical reference without the comparison. -/
theorem signed_right_maximum (hg : 0<Γ) (hb : 0<β) (hw : 0<w) :
    ∃ Y∈optimizerSet β (physicalF Γ β) 0, SignedCircle Y ∧
      (∀ Z∈optimizerSet β (physicalF Γ β) 0,oscProbe β Z w ≤ oscProbe β Y w) ∧
      ∃ (v : ℕ→ℝ) (A : ℕ→Kern), Tendsto v atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 Y) ∧
        ∀ j,0<v j ∧ Released hg hb (v j) w (A j) := by
  let v := fun n : ℕ=>1/((n:ℝ)+1)
  have h (n) : 0<v n := by unfold v;positivity
  have t : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A a using fun n=>fixed_release hg hb (h n) hw
  have l : Tendsto (fun n=>v n • probeMark hb w) atTop (𝓝 0) := by
    simpa using t.smul_const (probeMark hb w)
  obtain ⟨Y,φ,m,p,y⟩ := perturbed_subseq hg.le hb (physicalF_exact hg.le hb)
    (v:=A) l (fun n=>(a n).1)
  have q : FromRight β (physicalF Γ β) (probeMark hb w) Y :=
    ⟨v ∘ φ,A ∘ φ,t.comp m.tendsto_atTop,p,fun n=>⟨h _,(a _).1⟩⟩
  refine ⟨Y,y,signed_closed hg.le hb y p (fun n=>(a _).2.1),?_,v ∘ φ,A ∘ φ,
    t.comp m.tendsto_atTop,p,fun j=>⟨h _,a _⟩⟩
  intro Z z
  rw [←probe_pair hb,←probe_pair hb]
  exact right_maximizes hg.le hb (physicalF_exact hg.le hb) q z

end SK.Slab19
end

noncomputable section
open Set MeasureTheory Topology Filter ProbabilityTheory Micro WardSpectral
open scoped Classical ENNReal RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
variable {Γ β u w : ℝ} {Y D : Kern} {hg : 0<Γ} {hb : 0<β} {C : ℝ→ℝ}

/-- Recover the original physical selection interface from the same
sequence. Each tail concerns the literal path law at the indicated
generic perturbation and simultaneous tests of all oscillator modes. -/
theorem Released.harmonic (h : Released hg hb u w Y) :
    HarmonicLimit Γ hb (physicalF Γ β) (u • probeMark hb w) Y := by
  obtain ⟨_,_,r,s,V,_,l,p,t⟩ := h
  have c (j) : CommonProbes β (physicalF Γ β) (s j).mark := by
    obtain ⟨_,_,uniq,_⟩ := (s j).phase
    intro A a B b v
    rw [uniq A a,uniq B b]
  have f := physicalF_exact hg.le hb
  refine ⟨fun j=>(s j).L,V,l,p,fun j=>?_,?_⟩
  · obtain ⟨_,b,a,_,q,_⟩ := t j
    obtain ⟨n,W,U,v,x,y,z⟩ := (s j).harm
    exact ⟨⟨n.trans_le b,W,U,v,x,y.trans_le b,z⟩,c j,a,
      common_derivative hg.le hb f (c j) a,q,
      fun _ he=>common_tube hg.le hb f (c j) a he (by rw [dist_self];exact half_pos he)⟩
  · intro ε he
    filter_upwards [p.eventually (Metric.ball_mem_nhds Y (half_pos he))] with j hj
    exact common_tube hg.le hb f (c j) (t j).2.2.1 he hj

theorem signed_physical_cap (hg : 0<Γ) (hb : 0<β) (hw : 0<w) :
    ∃ Y, SignedCircle Y ∧ PhysicalCap Γ hb (physicalF Γ β) w Y ∧
      ∃ (v : ℕ→ℝ) (A : ℕ→Kern), Tendsto v atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 Y) ∧
        ∀ j,0<v j ∧ Released hg hb (v j) w (A j) := by
  obtain ⟨Y,y,clock,maximal,v,A,l,p,t⟩ := signed_right_maximum hg hb hw
  obtain ⟨Z,z,g⟩ := probe_cap_exists hg.le hb (physicalF_exact hg.le hb) w
  have e : oscProbe β Z w=oscProbe β Y w := le_antisymm (maximal Z z) (g.1 _ y)
  refine ⟨Y,clock,⟨y,maximal,e ▸ g.2.1,v,A,l,p,?_⟩,v,A,l,p,t⟩
  exact fun j=>⟨(t j).1,(t j).2.1,(t j).2.harmonic⟩

/-- The signed maximizing reading thus obtained suffices at each
frequency. A different zero-mark sampler would require a separate proof. -/
theorem signed_criterion (hg : 0<Γ) (hb : 0<β) (D : Kern) :
    SecantUpper Γ hb D ↔ ∀ w>0, ∃ Y, SignedCircle Y ∧
      PhysicalCap Γ hb (physicalF Γ β) w Y ∧ oscProbe β Y w ≤ oscProbe β D w := by
  constructor
  · intro t w hw
    obtain ⟨Y,c,p,_⟩ := signed_physical_cap hg hb hw
    exact ⟨Y,c,p,ray_thermodynamic_upper hg.le hb t hw p.1⟩
  · intro h
    apply cap_inequality hg.le hb
    intro w hw Z z
    obtain ⟨Y,_,p,b⟩ := h w hw
    exact (p.2.1 Z z.1).trans b

end SK.Slab19
end

noncomputable section
open Set MeasureTheory Topology Filter ProbabilityTheory Micro WardSpectral
open scoped Classical ENNReal RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
variable {Γ β : ℝ} {D : Kern} {C : ℝ→ℝ}

/-- A cofinal set of positive probe strengths is enough. At each of
these strengths take only a cofinal set of auxiliary budgets. The
volume limit still precedes both removals. -/
theorem secant_of_cofinal_samples (hg : 0<Γ) (hb : 0<β)
    (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t)<1)
    (samples : ∀ w>0, ∃ᶠ u : ℝ in 𝓝[>] 0, ∃ᶠ α : ℝ in 𝓝[>] 0,
      ∃ s : Sampled hg hb u w α, RayPhysicalStatic Γ β s.mark ∧
        ∃ j, R102PrimalMarkedThermalWords (Γ:=Γ) hb s.mark s.ρ j) :
    SecantUpper Γ hb D := by
  apply (signed_criterion hg hb D).mpr
  intro w hw
  obtain ⟨Z,c,p,_⟩ := signed_physical_cap hg hb hw
  refine ⟨Z,c,p,le_of_forall_pos_le_add ?_⟩
  intro ε he
  let χ := ∫ t in 0..β,C t
  let A := fun u : ℝ=>χ*(β*(2/β^2*u))
  have t : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (((show Tendsto (fun u : ℝ=>u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
        (2/β^2)).const_mul β).const_mul χ
  obtain ⟨u,k,hu,x,y⟩ := ((samples w hw).and_eventually
    ((show ∀ᶠ u : ℝ in 𝓝[>] 0,0<u from self_mem_nhdsWithin).and
      ((t.eventually (gt_mem_nhds (pow_pos (sub_pos.mpr χ1) 2))).and
        (t.eventually (gt_mem_nhds (mul_pos (mul_pos hb (pow_pos he 2)) (sub_pos.mpr χ1))))))).exists
  obtain ⟨Y,q,r⟩ := ray_fixed_positive (w:=w) hg hb ref base χ1 hu (by
    intro η hη
    obtain ⟨α,⟨s,S,j,a⟩,b⟩ := (k.and_eventually
      (show ∀ᶠ α : ℝ in 𝓝[>] 0,α<η from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη))).exists
    obtain ⟨d,W,U,v,l,n,e⟩ := s.harm
    exact ⟨s.L,⟨d.trans b,W,U,v,l,n.trans b,e⟩,s.center S a⟩) x
  have dist : ‖Y-D‖ < ε := lt_of_pow_lt_pow_left₀ 2 he.le
    (lt_of_mul_lt_mul_left (r.trans_lt ((div_lt_iff₀ (sub_pos.mpr χ1)).mpr y)) hb.le)
  have s := r102_original_printed_probe_sandwich hg.le hb p.1 q
  have h := le_of_mul_le_mul_left (s.1.trans s.2) hu
  rw [←dist_eq_norm] at dist
  exact h.trans (by linarith only [(le_abs_self _).trans ((probe_change hb Y D w).trans dist.le)])

end SK.Slab19
end
