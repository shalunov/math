module
public import PrintedLocalMultiplicity1141
@[expose] public section
open Set Function MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {W Y J : Type*} [MeasurableSpace W] [MeasurableSpace Y]
variable {H : J→Measure W} {q : W→Y} {μ : Measure Y}

def actualLiftSet (H : J→Measure W) (q : W→Y) (μ : Measure Y) : Set (Measure W) :=
  {v | IsFiniteMeasure v ∧ CountablyGeneratedAC H v ∧ v.map q=μ}

def finiteConvexFace (S K : Set (Measure W)) : Prop :=
  K⊆S ∧
  (∀ a∈K,∀ b∈K,∀ t : ENNReal,t≤1→t•a+(1-t)•b∈K) ∧
  (∀ a∈S,∀ b∈S,∀ t : ENNReal,0<t→t<1→t•a+(1-t)•b∈K→a∈K∧b∈K)

theorem positive_map_sub_formula (q : W→Y) (mq : Measurable q) {a b : Measure W}
    [IsFiniteMeasure b] (h : b≤a) :
    (a-b).map q=a.map q-b.map q := by
  have e := congrArg (Measure.map q) (Measure.sub_add_cancel_of_le h)
  rw [Measure.map_add _ _ mq] at e
  have e' := congrArg (fun u : Measure Y=>u-b.map q) e
  rwa [Measure.add_sub_cancel] at e'

theorem finiteConvexFace_absorbs_dominated (mq : Measurable q)
    (K : Set (Measure W)) (f : finiteConvexFace (actualLiftSet H q μ) K)
    {γ ρ : Measure W} (hγ : γ∈K) (hρ : ρ∈actualLiftSet H q μ)
    (c : ENNReal) (hc : c≠∞) (le : ρ≤c•γ) : ρ∈K := by
  have g := f.1 hγ
  let _ := g.1
  let _ := hρ.1
  let t : ENNReal := (c+2)⁻¹
  have t0 : t≠0 := ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨hc,by norm_num⟩)
  have tl : t<1 := ENNReal.inv_lt_one.2 (by
    exact (by norm_num : (1:ENNReal)<2).trans_le (le_add_left le_rfl))
  let _ : IsFiniteMeasure μ := g.2.2 ▸ inferInstanceAs (IsFiniteMeasure (γ.map q))
  have tT : t≠∞ := ne_of_lt (tl.trans ENNReal.one_lt_top)
  have le1 : t•ρ≤γ := by
    have htc : t*c≤1 := by
      calc
        t*c ≤ t*(c+2) := mul_le_mul_right (le_add_right le_rfl) _
        _ = 1 := ENNReal.inv_mul_cancel (by simp) (ENNReal.add_ne_top.2 ⟨hc,by norm_num⟩)
    refine Measure.le_iff.2 fun E _ => ?_
    rw [Measure.smul_apply,smul_eq_mul]
    calc
      t*ρ E ≤ t*((c•γ) E) := mul_le_mul_right (Measure.le_iff.1 le E ‹_›) _
      _ = (t*c)*γ E := by rw [Measure.smul_apply,smul_eq_mul,mul_assoc]
      _ ≤ γ E := by simpa using mul_le_mul_left htc (γ E)
  let _ : IsFiniteMeasure (t•ρ) := ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 tT) (measure_lt_top ρ _)⟩
  let u := γ-t•ρ
  have e0 : u+t•ρ=γ := Measure.sub_add_cancel_of_le le1
  let s := 1-t
  have s0 : s≠0 := tsub_pos_of_lt tl |>.ne'
  have st : s≠∞ := ne_top_of_le_ne_top (by simp) tsub_le_self
  let d := s⁻¹ • u
  let _ : IsFiniteMeasure u := isFiniteMeasure_of_le γ Measure.sub_le
  let _ : IsFiniteMeasure d := ⟨by
    change (s⁻¹ • u) univ < ⊤
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (ENNReal.inv_ne_top.2 s0)) (measure_lt_top u _)⟩
  have am : μ-t•μ=s•μ := by
    have he : s•μ+t•μ=μ := by
      rw [← add_smul,show s+t=1 from tsub_add_cancel_of_le tl.le,one_smul]
    calc
      _ = (s•μ+t•μ)-t•μ := congrArg (fun a : Measure Y=>a-t•μ) he.symm
      _ = _ := @Measure.add_sub_cancel _ _ _ _ ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 tT) (measure_lt_top μ _)⟩
  have dm : d.map q=μ := by
    unfold d u
    rw [Measure.map_smul _ mq.aemeasurable,positive_map_sub_formula q mq le1,Measure.map_smul _ mq.aemeasurable,
      g.2.2,hρ.2.2,am,smul_smul,ENNReal.inv_mul_cancel s0 st,one_smul]
  have dc : CountablyGeneratedAC H d :=
    (g.2.1.mono (Measure.sub_le : u≤γ)).smul _
  have ed : t•ρ+(1-t)•d=γ := by
    change t•ρ+s•(s⁻¹•u)=γ
    rw [smul_smul,ENNReal.mul_inv_cancel s0 st,one_smul,add_comm]
    exact e0
  exact (f.2.2 ρ hρ d ⟨inferInstance,dc,dm⟩ t (pos_iff_ne_zero.2 t0) tl (ed.symm ▸ hγ)).1


theorem measure_smul_order {σ : Measure W} {a b : ENNReal} (h : a≤b) : a•σ≤b•σ := by
  intro E
  simpa only [Measure.smul_apply,smul_eq_mul] using mul_le_mul_left h (σ E)

theorem face_combine_dominated
    (K : Set (Measure W)) (f : finiteConvexFace (actualLiftSet H q μ) K)
    {a b γ η : Measure W} (hγ : γ∈K) (hη : η∈K)
    {c d : ENNReal} (hc : c≠∞) (hd : d≠∞) (ha : a≤c•γ) (hb : b≤d•η) :
    ∃ z∈K, ∃ e : ENNReal, e≠∞ ∧ a+b≤e•z := by
  let t : ENNReal := 2⁻¹
  have ht : t ≤ 1 := by norm_num [t]
  have ht' : 1-t=t := by norm_num [t,ENNReal.sub_half]
  have hz := f.2.1 γ hγ η hη t ht
  refine ⟨t•γ+(1-t)•η,hz,2*(c+d),ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨hc,hd⟩),?_⟩
  rw [ht', ← smul_add,smul_smul, mul_assoc, mul_comm (c+d) t, ← mul_assoc,
    show (2:ENNReal)*t=1 from ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, smul_add]
  exact add_le_add (ha.trans (measure_smul_order (le_add_right le_rfl)))
      (hb.trans (measure_smul_order (le_add_left le_rfl)))

theorem ac_bounded_fragment_near {a γ : Measure W} [IsFiniteMeasure a] [IsFiniteMeasure γ]
    (h : a ≪ γ) {ε : ℝ} (he : 0<ε) :
    ∃ (v : Measure W) (c : ENNReal), c≠∞ ∧ v≤a ∧ v≤c•γ ∧
      (a univ).toReal - (v univ).toReal < ε := by
  let C (n : ℕ) := {x | a.rnDeriv γ x ≤ (↑(n+1) : ENNReal)}
  have hC (n : ℕ) : MeasurableSet (C n) := measurableSet_le (Measure.measurable_rnDeriv _ _) measurable_const
  have hMono : Monotone C := by
    intro i j hij x hx
    change a.rnDeriv γ x ≤ (↑(j+1):ENNReal)
    exact (show a.rnDeriv γ x ≤ (↑(i+1):ENNReal) from hx).trans
      (by exact_mod_cast Nat.succ_le_succ hij)
  have hcover : ∀ᵐ x ∂a, x∈ ⋃ n,C n := by
    filter_upwards [h.ae_le (Measure.rnDeriv_lt_top a γ)] with x hx
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx.ne
    exact mem_iUnion.2 ⟨n, hn.le.trans (by exact_mod_cast Nat.le_succ n)⟩
  have ht : Tendsto (fun n=>a (C n)) atTop (𝓝 (a univ)) := by
    have e : a (⋃ n,C n)=a univ := measure_congr
      (hcover.mono (fun _ hx => by simp [hx]))
    rw [← e]
    exact tendsto_measure_iUnion_atTop hMono
  have htl : Tendsto (fun n=>(a (C n)).toReal) atTop (𝓝 (a univ).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top a univ)).tendsto.comp ht
  obtain ⟨n,hn⟩ := ((tendsto_order.1 htl).1 ((a univ).toReal-ε) (sub_lt_self _ he)).exists
  refine ⟨a.restrict (C n),↑(n+1),ENNReal.natCast_ne_top _,Measure.restrict_le_self,?_,?_⟩
  · rw [← Measure.withDensity_rnDeriv_eq _ _ h,restrict_withDensity (hC n)]
    calc
      _ ≤ (γ.restrict (C n)).withDensity (fun _ => (↑(n+1):ENNReal)) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem (μ := γ) (hC n)] with x hx
        exact hx
      _ ≤ _ := by rw [withDensity_const]; exact smul_le_smul_left _ Measure.restrict_le_self
  · rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    linarith


theorem finite_partial_sum_mass_real {u : ℕ→Measure W} [IsFiniteMeasure (Measure.sum u)]
    (S : Finset ℕ) :
    (((∑ k∈S,u k) : Measure W) univ).toReal = ∑ k∈S,(u k univ).toReal := by
  classical
  let _ : ∀ n,IsFiniteMeasure (u n) := fun n=>isFiniteMeasure_of_le (Measure.sum u) (Measure.le_sum u n)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hn ih =>
    have H : (∑ i∈S, u i) ≤ Measure.sum u := by
      refine Measure.le_iff.2 fun E hE=> ?_
      rw [Measure.finsetSum_apply,Measure.sum_apply _ hE]
      exact ENNReal.sum_le_tsum _
    rw [Finset.sum_insert hn,Finset.sum_insert hn,Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (ne_top_of_le_ne_top (measure_ne_top _ _) (H _)),ih]

theorem face_generated_subfragment {K' : Type*}
    (T : K'→Measure W) [∀ i,IsFiniteMeasure (T i)] (K : Set (Measure W))
    (f : finiteConvexFace (actualLiftSet H q μ) K) (hT : ∀ i,T i∈K)
    {γ₀ : Measure W} (h₀ : γ₀∈K)
    (ρ : Measure W) [IsFiniteMeasure ρ] (hρ : CountablyGeneratedAC T ρ)
    {ε : ℝ} (he : 0<ε) :
    ∃ (v γ : Measure W) (c : ENNReal), γ∈K ∧ c≠∞ ∧ v≤ρ ∧ v≤c•γ ∧
      (ρ univ).toReal-(v univ).toReal<ε := by
  classical
  obtain ⟨u,hu,hpiece⟩ := generatedAC_principal_pieces T ρ hρ
  let _ : IsFiniteMeasure (Measure.sum u) := hu ▸ inferInstanceAs (IsFiniteMeasure ρ)
  let _ : ∀ k,IsFiniteMeasure (u k) := fun k=>isFiniteMeasure_of_le (Measure.sum u) (Measure.le_sum u k)
  have hmass : ∑' k,u k univ = ρ univ := by rw [← Measure.sum_apply _ MeasurableSet.univ,hu]
  have hlim : Tendsto (fun N=> (∑ k∈Finset.range N,u k univ).toReal) atTop (𝓝 (ρ univ).toReal) := by
    have htl := (ENNReal.summable.hasSum (f := fun k=>u k univ)).tendsto_sum_nat
    rw [hmass] at htl
    exact (ENNReal.continuousAt_toReal (measure_ne_top ρ univ)).tendsto.comp htl
  obtain ⟨N,hN⟩ := ((tendsto_order.1 hlim).1 ((ρ univ).toReal-ε/2) (by linarith)).exists
  let δ := ε/(2*(N+1))
  have hp : 0 < 2*((N:ℝ)+1) := by positivity
  have hd : 0<δ := div_pos he hp
  have each (k : ℕ) : ∃ (v γ : Measure W) (c : ENNReal), γ∈K ∧ c≠∞ ∧
      v≤u k ∧ v≤c•γ ∧ (u k univ).toReal-(v univ).toReal<δ := by
    rcases hpiece k with e | ⟨i,hi⟩
    · exact ⟨0,γ₀,0,h₀,by simp,bot_le,bot_le,by simpa [e] using hd⟩
    · obtain ⟨v,c,hc,hv,hb,hh⟩ := ac_bounded_fragment_near hi hd
      exact ⟨v,T i,c,hT i,hc,hv,hb,hh⟩
  choose v γ c hγ hc hv hb herr using each
  have hvc (S : Finset ℕ) : (∑ k∈S,v k)≤∑ k∈S,u k :=
    Finset.sum_le_sum fun k _=>hv k
  have hsum (S : Finset ℕ) : ∃ z∈K, ∃ e : ENNReal, e≠∞ ∧ (∑ k∈S,v k)≤e•z := by
    induction S using Finset.induction_on with
    | empty => exact ⟨γ₀,h₀,0,by simp,by simp⟩
    | @insert k S hn ih =>
      obtain ⟨z,hz,e,he,hb'⟩ := ih
      rw [Finset.sum_insert hn]
      exact face_combine_dominated K f (hγ k) hz (hc k) he (hb k) hb'
  obtain ⟨z,hz,e,het,hbound⟩ := hsum (Finset.range N)
  have hVle : Measure.sum v ≤ Measure.sum u := by
    refine Measure.le_iff.2 fun E hE=> ?_
    rw [Measure.sum_apply _ hE,Measure.sum_apply _ hE]
    exact ENNReal.tsum_le_tsum (fun n=>hv n E)
  let _ : IsFiniteMeasure (Measure.sum v) := isFiniteMeasure_of_le (Measure.sum u) hVle
  have htermSum : ∑ k∈Finset.range N, ((u k univ).toReal-(v k univ).toReal) ≤ (N:ℝ)*δ := by
    calc
      _ ≤ ∑ _k∈Finset.range N,δ := Finset.sum_le_sum fun k _=>(herr k).le
      _ = _ := by simp
  have hδ : (N:ℝ)*δ < ε/2 := by
    unfold δ
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    rw [mul_comm (N:ℝ),div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_lt_iff₀ hp).2
    nlinarith
  have hU (S : Finset ℕ) : (∑ k∈S,u k) ≤ Measure.sum u := by
    refine Measure.le_iff.2 fun E hE=> ?_
    rw [Measure.finsetSum_apply,Measure.sum_apply _ hE]
    exact ENNReal.sum_le_tsum _
  refine ⟨∑ k∈Finset.range N,v k,z,e,hz,het,(hvc _).trans ((hU _).trans_eq hu),hbound,?_⟩
  have hNx : (ρ univ).toReal-ε/2 < ((∑ k∈Finset.range N,u k) univ).toReal := by
    convert hN using 2
    exact Measure.finsetSum_apply _ _ _
  rw [finite_partial_sum_mass_real (u := v)]
  rw [finite_partial_sum_mass_real (u := u)] at hNx
  rw [Finset.sum_sub_distrib] at htermSum
  linarith

#print axioms face_generated_subfragment
#print axioms finiteConvexFace_absorbs_dominated

#print axioms face_combine_dominated
#print axioms ac_bounded_fragment_near

end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
