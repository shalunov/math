module

public import E0OrdinaryConverse
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Sort

/-! The compact-allowance nonattainment converse, independent of the price gap. -/

public section

open scoped Classical Topology BigOperators ENNReal
open Set Filter MeasureTheory Metric Function Topology
open InvariantsUniversality.Transport.Quotas InvariantsUniversality.Transport.MomentSchedule
open InvariantsUniversality.Transport.SmoothAgreement InvariantsUniversality.Transport.E0Converse
open InvariantsUniversality.HKLEmbedding InvariantsUniversality.HKLColoring

namespace InvariantsUniversality.Transport.E0CompactConverse

private abbrev D := Tape × Tape

private abbrev Word (n : ℕ) := Fin n → Bool

private def pref (n : ℕ) (a : Tape) : Word n := fun i => a i

private noncomputable def rank (n : ℕ) : Lex (Word n) ≃o Fin (2 ^ n) :=
  (Fintype.orderIsoFinOfCardEq (Lex (Word n)) (by
    change Fintype.card (Word n) = 2 ^ n
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool])).symm

private instance rankNeZero (n : ℕ) : NeZero (2 ^ n) := ⟨by positivity⟩

private noncomputable def step (n : ℕ) : Word n ≃ Word n :=
  (rank n).toEquiv.trans ((Equiv.addRight 1).trans (rank n).symm.toEquiv)

private def replace (n : ℕ) (w : Word n) (a : Tape) : Tape :=
  fun i => if hi : i < n then w ⟨i,hi⟩ else a i

private theorem pref_replace (n : ℕ) (w : Word n) (a : Tape) : pref n (replace n w a) = w := by
  apply funext
  intro i
  exact dite_eq_left i.isLt

private theorem pref_cont (n : ℕ) : Continuous (pref n) := by
  change Continuous (fun a : Tape => (fun i : Fin n => a i))
  exact continuous_pi fun i => continuous_apply (i : ℕ)

private theorem step_cont (n : ℕ) : Continuous (step n) := by
  exact continuous_of_discreteTopology

private def wrap (n : ℕ) (a : Tape) : Prop := (rank n (pref n a)).val + 1 = 2 ^ n

private theorem wrap_clopen (n : ℕ) : IsClopen {z : D | wrap n z.1} := by
  exact (isClopen_discrete {w : Word n | (rank n w).val + 1 = 2 ^ n}).preimage
    ((pref_cont n).comp continuous_fst)

private theorem step_strict (n : ℕ) (a : Tape) (h : ¬ wrap n a) :
    (toLex (pref n a)) < (toLex (step n (pref n a))) := by
  apply (rank n).lt_iff_lt.mp
  change (rank n (pref n a)).val < (rank n ((step n) (pref n a))).val
  have he : rank n ((step n) (pref n a)) = rank n (pref n a) + 1 := by
    change rank n ((rank n).symm (rank n (pref n a) + 1)) = _
    exact (rank n).apply_symm_apply _
  rw [he,Fin.val_add]
  have hm : 1 < 2 ^ n := by
    dsimp [wrap] at h
    have ht := (rank n (pref n a)).isLt
    omega
  have h1 : (1 : Fin (2 ^ n)).val = 1 := by
    change 1 % 2 ^ n = 1
    exact Nat.mod_eq_of_lt hm
  rw [h1,Nat.mod_eq_of_lt]
  · omega
  · have hh := (rank n (pref n a)).isLt
    dsimp [wrap] at h
    omega

private noncomputable def T (n : ℕ) (z : D) : D :=
  (replace n (step n (pref n z.1)) z.1,
    if wrap n z.1 then everywhereFlip z.2 else prefixFlip n z.2)

private theorem pref_T (n : ℕ) (z : D) : pref n (T n z).1 = step n (pref n z.1) :=
  pref_replace n _ _

private theorem T_cont (n : ℕ) : Continuous (T n) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    by_cases hi : i < n
    · simp only [replace,dite_eq_left hi]
      exact (continuous_apply (⟨i,hi⟩ : Fin n)).comp
        ((step_cont n).comp ((pref_cont n).comp continuous_fst))
    · simp only [replace,dite_eq_right hi]
      exact (continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : D → Tape))
  · exact Continuous.if (by rw [(wrap_clopen n).frontier_eq]; simp)
      (everywhereFlip_continuous.comp continuous_snd) ((prefixFlip_continuous n).comp continuous_snd)

private theorem T_inj (n : ℕ) : Injective (T n) := by
  intro z w h
  have hfirst := congrArg Prod.fst h
  have hpre : pref n z.1 = pref n w.1 :=
    (step n).injective (by simpa only [pref_T] using congrArg (pref n) hfirst)
  have ha : z.1 = w.1 := by
    funext i
    by_cases hi : i < n
    · exact congrFun hpre ⟨i,hi⟩
    · simpa only [T,replace,dite_eq_right hi] using congrFun hfirst i
  have hsecond := congrArg Prod.snd h
  change (if wrap n z.1 then everywhereFlip z.2 else prefixFlip n z.2) =
    (if wrap n w.1 then everywhereFlip w.2 else prefixFlip n w.2) at hsecond
  rw [← ha] at hsecond
  refine Prod.ext ha (funext fun i => ?_)
  by_cases hw : wrap n z.1
  · simpa [hw,everywhereFlip] using congrFun hsecond i
  · by_cases hi : i < n <;> simpa [hw,prefixFlip,hi] using congrFun hsecond i

private theorem T_second_disagrees (n : ℕ) (z : D) (i : ℕ) (hi : i < n) :
    (T n z).2 i ≠ z.2 i := by
  change (if wrap n z.1 then everywhereFlip z.2 else prefixFlip n z.2) i ≠ z.2 i
  by_cases h : wrap n z.1 <;> cases hb : z.2 i <;> simp [h,everywhereFlip,prefixFlip,hi,hb]

private def ConstFrom (N : ℕ) (a : Tape) : Prop := ∀ i, N ≤ i → a i = a N

private abbrev FiniteTapes (N : ℕ) := {a : D // ConstFrom N a.1 ∧ ConstFrom N a.2}

private instance finiteTapes_finite (N : ℕ) : Finite (FiniteTapes N) := by
  refine Finite.of_injective
    (fun a : FiniteTapes N => ((pref N a.val.1,a.val.1 N),(pref N a.val.2,a.val.2 N))) ?_
  intro a b h
  apply Subtype.ext
  have hh1 := Prod.ext_iff.mp (congrArg Prod.fst h)
  have hh2 := Prod.ext_iff.mp (congrArg Prod.snd h)
  apply Prod.ext
  · funext i
    by_cases hi : i < N
    · exact congrFun hh1.1 ⟨i,hi⟩
    · exact (a.property.1 i (le_of_not_gt hi)).trans (hh1.2.trans (b.property.1 i (le_of_not_gt hi)).symm)
  · funext i
    by_cases hi : i < N
    · exact congrFun hh2.1 ⟨i,hi⟩
    · exact (a.property.2 i (le_of_not_gt hi)).trans (hh2.2.trans (b.property.2 i (le_of_not_gt hi)).symm)

private instance finiteTapes_nonempty (N : ℕ) : Nonempty (FiniteTapes N) :=
  ⟨⟨⟨fun _ => false,fun _ => false⟩,fun _ _ => rfl,fun _ _ => rfl⟩⟩

private theorem T_constFrom (n N : ℕ) (hn : n ≤ N) (z : FiniteTapes N) :
    ConstFrom N (T n z.1).1 ∧ ConstFrom N (T n z.1).2 := by
  have H : ¬ N < n := not_lt_of_ge hn
  constructor <;> intro i hi
  · simp [T,replace,not_lt_of_ge (hn.trans hi),H,z.property.1 i hi]
  · by_cases hw : wrap n z.val.1
    · simp [T,hw,everywhereFlip,z.property.2 i hi]
    · simp [T,hw,prefixFlip,not_lt_of_ge (hn.trans hi),H,z.property.2 i hi]

private noncomputable def T_lift (n N : ℕ) (hn : n ≤ N) : FiniteTapes N ≃ FiniteTapes N :=
  Equiv.ofBijective (fun z => ⟨T n z.val,T_constFrom n N hn z⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => Subtype.ext (T_inj n (congrArg Subtype.val h)))

private theorem exists_common_rotation_law :
    ∃ p : ProbabilityMeasure D, ∀ n, p.map (T n) = p := by
  let (N : ℕ) : Fintype (FiniteTapes N) := Fintype.ofFinite _
  let P (N : ℕ) := (finiteCountingProbability (FiniteTapes N)).map Subtype.val
  apply exists_common_fixed_probability_of_eventually_fixed P T T_cont
  intro n
  filter_upwards [eventually_ge_atTop n] with N hN
  let e := T_lift n N hN
  apply Subtype.ext
  change Measure.map (T n) (Measure.map (Subtype.val : FiniteTapes N → D) ((finiteCountingProbability (FiniteTapes N)) : Measure (FiniteTapes N))) = _
  have hm : Measurable (Subtype.val : FiniteTapes N → D) := measurable_subtype_coe
  have he : T n ∘ Subtype.val = Subtype.val ∘ e := rfl
  rw [Measure.map_map (T_cont n).measurable hm,he,← Measure.map_map hm (measurable_of_countable e)]
  exact congrArg (fun p : ProbabilityMeasure (FiniteTapes N) =>
    (p.map (Subtype.val : FiniteTapes N → D) : Measure D)) (finiteCountingProbability_map_equiv e)

private noncomputable def obs (n : ℕ) (a : Tape) : ℝ := ((rank n (pref n a)).val : ℝ)

private theorem obs_bound (n : ℕ) (a : Tape) : |obs n a| ≤ (2 : ℝ)^n := by
  rw [obs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (rank n (pref n a)).isLt.le

private theorem obs_measurable (n : ℕ) : Measurable (obs n) :=
  (measurable_of_countable (fun w : Word n => ((rank n w).val : ℝ))).comp (pref_cont n).measurable

private theorem prefix_uniform (p : ProbabilityMeasure D) (n : ℕ) (hp : p.map (T n) = p)
    (j : Fin (2 ^ n)) :
    (p : Measure D).real {z | rank n (pref n z.1) = j} = ((2 : ℝ)^n)⁻¹ := by
  let Q (i : Fin (2 ^ n)) := {z : D | rank n (pref n z.1) = i}
  have hQ (i : Fin (2 ^ n)) : MeasurableSet (Q i) :=
    ((measurable_of_countable (fun w : Word n => rank n w)).comp
      ((pref_cont n).measurable.comp measurable_fst)) (measurableSet_singleton i)
  let a (i : Fin (2 ^ n)) := (p : Measure D).real (Q i)
  have hs (i : Fin (2 ^ n)) : a (i + 1) = a i := by
    have H := congrArg (fun q : ProbabilityMeasure D => (q : Measure D) (Q (i + 1))) hp
    change ((p : Measure D).map (T n)) (Q (i+1)) = _ at H
    rw [Measure.map_apply (T_cont n).measurable (hQ _)] at H
    have Hq : T n ⁻¹' (Q (i+1)) = Q i := by
      ext z
      change rank n (pref n (T n z).1) = i+1 ↔ _
      rw [pref_T]
      change rank n ((rank n).symm (rank n (pref n z.1)+1)) = i+1 ↔ _
      rw [(rank n).apply_symm_apply]
      exact add_right_cancel_iff
    rw [Hq] at H
    exact congrArg ENNReal.toReal H.symm
  have walk (k : ℕ) : a (Fin.ofNat (2 ^ n) k) = a 0 := by
    induction k with
    | zero => congr 1
    | succ k hk =>
      have H : Fin.ofNat (2 ^ n) (k+1) = Fin.ofNat (2 ^ n) k + 1 := by
        apply Fin.ext
        simp only [Fin.val_ofNat,Fin.val_add]
        change (k+1) % (2 ^ n) = (k % (2 ^ n) + 1 % (2 ^ n)) % (2 ^ n)
        exact Nat.add_mod ..
      rw [H,hs,hk]
  have ha (i : Fin (2 ^ n)) : a i = a j := by
    have eqcast (l : Fin (2 ^ n)) : Fin.ofNat (2 ^ n) l.val = l :=
      Fin.ext (by rw [Fin.val_ofNat,Nat.mod_eq_of_lt l.isLt])
    have H := walk i.val
    have J := walk j.val
    rw [eqcast] at H J
    exact H.trans J.symm
  have hu : (⋃ i, Q i) = univ := eq_univ_of_forall fun z => mem_iUnion.mpr ⟨_,rfl⟩
  have hd : Pairwise (Disjoint on Q) := by
    intro i k hik
    exact disjoint_left.mpr fun z (hi : rank n (pref n z.1) = i) (hk : rank n (pref n z.1) = k) =>
      hik (hi.symm.trans hk)
  have he := measureReal_iUnion_fintype (μ := (p : Measure D)) hd hQ
  rw [hu,probReal_univ] at he
  change 1 = ∑ i, a i at he
  simp only [ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  change a j = _
  have h0 : (2 : ℝ)^n ≠ 0 := by positivity
  calc
    a j = ((2 : ℝ)^n)⁻¹ * ((2 : ℝ)^n * a j) := by rw [← mul_assoc,inv_mul_cancel₀ h0,one_mul]
    _ = _ := by rw [← he,mul_one]

private theorem wrap_mass (p : ProbabilityMeasure D) (n : ℕ) (hp : p.map (T n) = p) :
    (p : Measure D).real {z | wrap n z.1} = ((2 : ℝ)^n)⁻¹ := by
  let j : Fin (2 ^ n) := ⟨2^n-1, by
    have H : 0 < (2:ℕ)^n := by positivity
    omega⟩
  have he : {z : D | wrap n z.1} = {z | rank n (pref n z.1) = j} := by
    ext z
    change (rank n (pref n z.1)).val + 1 = 2^n ↔ rank n (pref n z.1) = j
    rw [← Fin.val_inj]
    have H : 0 < (2:ℕ)^n := by positivity
    change _ ↔ (rank n (pref n z.1)).val = 2^n-1
    omega
  rw [he]
  exact prefix_uniform p n hp j

private theorem invpow_tendsto : Tendsto (fun n : ℕ => ((2 : ℝ)^n)⁻¹) atTop (𝓝 0) := by
  simpa only [inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)

private theorem rotation_law_atomless (p : ProbabilityMeasure D) (hp : ∀ n, p.map (T n) = p) :
    NullSingletonClass (p : Measure D) := by
  constructor
  intro z
  have hm (n : ℕ) : (p : Measure D).real {z} ≤ ((2 : ℝ)^n)⁻¹ := by
    rw [← prefix_uniform p n (hp n) (rank n (pref n z.1))]
    apply measureReal_mono
    · exact singleton_subset_iff.mpr rfl
    · exact measure_ne_top _ _
  have h0 : (p : Measure D).real {z} = 0 :=
    le_antisymm (ge_of_tendsto' invpow_tendsto hm) measureReal_nonneg
  rw [measureReal_def,ENNReal.toReal_eq_zero_iff] at h0
  exact h0.resolve_right (measure_ne_top _ _)

private theorem nonwrap_increases (n : ℕ) (z : D) (h : ¬ wrap n z.1) :
    (∀ m, obs m z.1 ≤ obs m (T n z).1) ∧ obs n z.1 < obs n (T n z).1 := by
  have hn : toLex (pref n z.1) < toLex (pref n (T n z).1) := by
    rw [pref_T]
    exact step_strict n z.1 h
  have hstrict (m : ℕ) (hh : toLex (pref m z.1) < toLex (pref m (T n z).1)) :
      obs m z.1 < obs m (T n z).1 := by
    change ((rank m (pref m z.1)).val : ℝ) < ((rank m (pref m (T n z).1)).val : ℝ)
    exact_mod_cast ((rank m).strictMono hh)
  refine ⟨?_,hstrict n hn⟩
  intro m
  obtain ⟨i,he,hlt⟩ : Pi.Lex (· < ·) (fun {_:Fin n} => (· < ·)) (pref n z.1) (pref n (T n z).1) := hn
  change z.1 i < (T n z).1 i at hlt
  by_cases hi : (i : ℕ) < m
  · have hm : toLex (pref m z.1) < toLex (pref m (T n z).1) := by
      refine ⟨⟨i,hi⟩,fun k hk => ?_,hlt⟩
      have hkn : (k : ℕ) < n := (show (k : ℕ) < (i : ℕ) from hk).trans i.isLt
      exact he ⟨k,hkn⟩ hk
    exact (hstrict m hm).le
  · have hm : pref m z.1 = pref m (T n z).1 := by
      funext k
      have hk : (k : ℕ) < (i : ℕ) := k.isLt.trans_le (le_of_not_gt hi)
      exact he ⟨k,hk.trans i.isLt⟩ hk
    exact le_of_eq (congrArg (fun w : Word m => ((rank m w).val : ℝ)) hm)

private def twoEZero (z w : D) : Prop := TauCeti.eZero z.1 w.1 ∧ TauCeti.eZero z.2 w.2

private theorem twoEZero_graph_iff (n : ℕ) (z : D) :
    twoEZero z (T n z) ↔ ¬ wrap n z.1 := by
  have H : TauCeti.eZero z.1 (T n z).1 := by
    apply TauCeti.eZero_iff.mpr
    filter_upwards [eventually_ge_atTop n] with i hi
    simp [T,replace,not_lt_of_ge hi]
  by_cases hw : wrap n z.1
  · have h2 : ¬ TauCeti.eZero z.2 (T n z).2 := by
      simpa only [T,ite_eq_left hw] using not_eZero_everywhereFlip z.2
    simp [twoEZero,h2,hw]
  · have h2 : TauCeti.eZero z.2 (T n z).2 := by
      simpa only [T,ite_eq_right hw] using eZero_prefixFlip n z.2
    simp [twoEZero,H,h2,hw]

private def graphT (n : ℕ) : Set (D × D) := range fun z => (z,T n z)

private theorem closed_graphT (n : ℕ) : IsClosed (graphT n) :=
  (isCompact_range (continuous_id.prodMk (T_cont n))).isClosed

private def H0 : Set (D × D) := closure (⋃ n, graphT n)

private theorem graphT_sub_H0 (n : ℕ) : graphT n ⊆ H0 :=
  (subset_iUnion graphT n).trans subset_closure

private theorem in_H0_success (z w : D) (h : (z,w) ∈ H0) (hE : twoEZero z w) :
    (∀ m, obs m z.1 ≤ obs m w.1) ∧ ∃ m, obs m z.1 < obs m w.1 := by
  obtain ⟨k,hk⟩ := (TauCeti.eZero_iff.mp hE.2).exists
  let C : Set (D × D) := {p | p.1.2 k ≠ p.2.2 k}
  have hC : IsClosed C := by
    apply IsOpen.isClosed_compl
    have hc : Continuous (fun p : D × D => (p.1.2 k,p.2.2 k)) :=
      ((continuous_apply k).comp (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_apply k).comp (continuous_snd.comp continuous_snd))
    exact (isOpen_discrete {p : Bool × Bool | p.1 = p.2}).preimage hc
  let S : Set (D × D) := (⋃ i : Fin (k+1), graphT i) ∪ C
  have hS : IsClosed S := (isClosed_iUnion_of_finite fun _ => closed_graphT _).union hC
  have hsub : (⋃ n, graphT n) ⊆ S := by
    rintro _ hp
    obtain ⟨n,⟨u,rfl⟩⟩ := mem_iUnion.mp hp
    by_cases hn : n < k+1
    · exact Or.inl (mem_iUnion.mpr ⟨⟨n,hn⟩,mem_range_self _⟩)
    · exact Or.inr ((T_second_disagrees n u k (by omega)).symm)
  rcases (hS.closure_subset_iff.mpr hsub h : (z,w) ∈ S) with hs | hs
  · obtain ⟨n,⟨u,he⟩⟩ := mem_iUnion.mp hs
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change u = z at h1
    change T n u = w at h2
    subst z
    subst w
    obtain ⟨hall,hlt⟩ := nonwrap_increases n u ((twoEZero_graph_iff n u).mp hE)
    exact ⟨hall,n,hlt⟩
  · exact (hs hk).elim

private def interleave (z : D) : Tape :=
  fun i => if i % 2 = 0 then z.1 (i/2) else z.2 (i/2)

private theorem interleave_even (z : D) (i : ℕ) : interleave z (2*i) = z.1 i := by
  have hh : (2*i) / 2 = i := by omega
  simp [interleave,hh]

private theorem interleave_odd (z : D) (i : ℕ) : interleave z (2*i+1) = z.2 i := by
  have hh : (2*i+1) / 2 = i := by omega
  simp [interleave,hh]

private theorem interleave_cont : Continuous interleave := by
  apply continuous_pi
  intro i
  exact continuous_if_const (i % 2 = 0)
    (fun _ => (continuous_apply (i/2)).comp continuous_fst)
    (fun _ => (continuous_apply (i/2)).comp continuous_snd)

private theorem interleave_inj : Injective interleave := by
  intro z w h
  exact Prod.ext (funext fun i => by simpa only [interleave_even] using congrFun h (2*i))
    (funext fun i => by simpa only [interleave_odd] using congrFun h (2*i+1))

private theorem interleave_red (z w : D) : TauCeti.eZero (interleave z) (interleave w) ↔ twoEZero z w := by
  rw [twoEZero,TauCeti.eZero_iff,TauCeti.eZero_iff,TauCeti.eZero_iff]
  simp only [eventually_atTop]
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨⟨N,fun i hi => by simpa only [interleave_even] using hN (2*i) (by omega)⟩,
      ⟨N,fun i hi => by simpa only [interleave_odd] using hN (2*i+1) (by omega)⟩⟩
  · rintro ⟨⟨N,hN⟩,⟨M,hM⟩⟩
    exact ⟨2*(N+M),fun i hi => by
      by_cases H : i % 2 = 0
      · simp only [interleave,ite_eq_left H]
        exact hN (i/2) (by omega)
      · simp only [interleave,ite_eq_right H]
        exact hM (i/2) (by omega)⟩

section Ambient

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def graphCoupling (p : ProbabilityMeasure D) (J : D → X)
    (hJ : Measurable J) (n : ℕ) (hp : p.map (T n) = p) : CompactQuotaLaw (p.map J) (p.map J) := by
  let g (z : D) := (J z,J (T n z))
  have hg : Measurable g := hJ.prodMk (hJ.comp (T_cont n).measurable)
  refine ⟨p.map g,Subtype.ext ?_,Subtype.ext ?_⟩
  · change ((p : Measure D).map g).map Prod.fst = (p : Measure D).map J
    rw [Measure.map_map measurable_fst hg]
    rfl
  · change ((p : Measure D).map g).map Prod.snd = (p : Measure D).map J
    rw [Measure.map_map measurable_snd hg]
    change (p : Measure D).map (J ∘ T n) = _
    rw [← Measure.map_map hJ (T_cont n).measurable]
    exact congrArg (fun q : ProbabilityMeasure D => (q : Measure D).map J) hp

private theorem ambient_atomless (p : ProbabilityMeasure D) (hp : NullSingletonClass (p : Measure D))
    (J : D → X) (hJ : Measurable J) (hi : Injective J) :
    NullSingletonClass (p.map J : Measure X) := by
  let _ := hp
  constructor
  intro x
  change ((p : Measure D).map J) {x} = 0
  rw [Measure.map_apply hJ (measurableSet_singleton _)]
  by_cases hx : x ∈ range J
  · obtain ⟨z,rfl⟩ := hx
    have he : J ⁻¹' {J z} = {z} := by
      ext v
      exact hi.eq_iff
    rw [he,measure_singleton]
  · have he : J ⁻¹' {x} = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => hx ⟨z,hz⟩
    rw [he,measure_empty]

private theorem ae_mem_of_mass_one {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {s : Set Y} (hs : MeasurableSet s) (h : μ s = 1) : ∀ᵐ z ∂μ, z ∈ s := by
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff hs).mpr h

private theorem mass_one_of_real_mass_one {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {s : Set Y} (h : μ.real s = 1) : μ s = 1 := by
  have hm := ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) ENNReal.one_ne_top
  exact hm.mp (h.trans ENNReal.toReal_one.symm)

private theorem no_perfect_agreement (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (J : D → X) (hJ : Continuous J) (hi : Injective J)
    (hred : ∀ z w, twoEZero z w ↔ E (J z) (J w))
    (μ : ProbabilityMeasure X) (q : CompactQuotaLaw μ μ)
    (hallow : q.measure ((Prod.map J J) '' H0) = 1) :
    q.measure.real (graphOf E) < 1 := by
  apply lt_of_le_of_ne measureReal_le_one
  intro hscore
  have hc : IsCompact ((Prod.map J J) '' H0) :=
    (isClosed_closure (s := ⋃ n, graphT n)).isCompact.image (hJ.prodMap hJ)
  have ha := ae_mem_of_mass_one hc.isClosed.measurableSet hallow
  have hgood := ae_mem_of_mass_one hE (mass_one_of_real_mass_one hscore)
  let e := (hJ.isClosedEmbedding hi).measurableEmbedding
  let f (n : ℕ) (x : X) := obs n ((e.invFun x).1)
  have hf (n : ℕ) : Measurable (f n) := (obs_measurable n).comp
    (measurable_fst.comp e.measurable_invFun)
  have hfi (n : ℕ) (ρ : X × X → X) (hρ : Measurable ρ) :
      Integrable (f n ∘ ρ) q.measure :=
    Integrable.of_bound ((hf n).comp hρ).aestronglyMeasurable ((2 : ℝ)^n)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact obs_bound n _)
  have hread : ∀ᵐ z ∂q.measure, (∀ n, f n z.1 ≤ f n z.2) ∧ ∃ n, f n z.1 < f n z.2 := by
    filter_upwards [ha,hgood] with z hhz hz
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := hhz
    obtain ⟨hle,hlt⟩ := in_H0_success u v hu ((hred u v).mpr hz)
    change (∀ n, f n (J u) ≤ f n (J v)) ∧ ∃ n, f n (J u) < f n (J v)
    simp only [f,e.leftInverse_invFun.eq]
    exact ⟨hle,hlt⟩
  have hdiff (n : ℕ) : ∀ᵐ z ∂q.measure, f n z.2 - f n z.1 = 0 := by
    have hI₁ := hfi n Prod.fst measurable_fst
    have hI₂ := hfi n Prod.snd measurable_snd
    have he₁ := congrArg (fun q' : ProbabilityMeasure X => (q' : Measure X)) q.property.1
    have he₂ := congrArg (fun q' : ProbabilityMeasure X => (q' : Measure X)) q.property.2
    change q.measure.map Prod.fst = (μ : Measure X) at he₁
    change q.measure.map Prod.snd = (μ : Measure X) at he₂
    have H₁ : (∫ z, f n z.1 ∂q.measure) = ∫ x, f n x ∂(μ : Measure X) := by
      rw [← he₁]
      exact (integral_map measurable_fst.aemeasurable (hf n).aestronglyMeasurable).symm
    have H₂ : (∫ z, f n z.2 ∂q.measure) = ∫ x, f n x ∂(μ : Measure X) := by
      rw [← he₂]
      exact (integral_map measurable_snd.aemeasurable (hf n).aestronglyMeasurable).symm
    have hnon : 0 ≤ᵐ[q.measure] (fun z => f n z.2 - f n z.1) :=
      hread.mono fun z hz => sub_nonneg.mpr (hz.1 n)
    apply (integral_eq_zero_iff_of_nonneg_ae hnon (hI₂.sub hI₁)).mp
    change (∫ z, (f n ∘ Prod.snd) z - (f n ∘ Prod.fst) z ∂q.measure) = 0
    rw [integral_sub hI₂ hI₁]
    change (∫ z, f n z.2 ∂q.measure) - (∫ z, f n z.1 ∂q.measure) = 0
    rw [H₂,H₁,sub_self]
  have hb := ae_all_iff.mpr hdiff
  obtain ⟨z,hz,_,n,hn⟩ := (hb.and hread).exists
  exact (ne_of_gt (sub_pos.mpr hn)) (hz n)

/-- The compact witness behind VII, Theorem 13.3.1, condition (4).
The `n`-th actual feasible graph has score `1 - 2^(-n)`; no
feasible coupling, graph or otherwise, has score one. -/
theorem compact_nonattainment_of_eZero_reduction (E : Setoid X)
    (hE : MeasurableSet (graphOf E))
    (j : Tape → X) (hj : Continuous j) (hi : Injective j)
    (hred : ∀ z w, TauCeti.eZero z w ↔ E (j z) (j w)) :
    ∃ (μ : ProbabilityMeasure X) (H : Set (X × X)),
      NullSingletonClass (μ : Measure X) ∧ IsCompact H ∧
      (∀ n : ℕ, ∃ q : CompactQuotaLaw μ μ, q.measure H = 1 ∧
        q.measure.real (graphOf E) = 1 - ((2 : ℝ)^n)⁻¹) ∧
      (∀ q : CompactQuotaLaw μ μ, q.measure H = 1 → q.measure.real (graphOf E) < 1) := by
  obtain ⟨p,hp⟩ := exists_common_rotation_law
  let J := j ∘ interleave
  have hJ := hj.comp interleave_cont
  have hJi := hi.comp interleave_inj
  let H := (Prod.map J J) '' H0
  have hH : IsCompact H := isClosed_closure.isCompact.image (hJ.prodMap hJ)
  have hJE (z w : D) : twoEZero z w ↔ E (J z) (J w) :=
    (interleave_red z w).symm.trans (hred _ _)
  let μ := p.map J
  refine ⟨μ,H,ambient_atomless p (rotation_law_atomless p hp) J hJ.measurable hJi,hH,?_,?_⟩
  · intro n
    let q := graphCoupling p J hJ.measurable n (hp n)
    let G (z : D) := (J z,J (T n z))
    have hG : Measurable G := hJ.measurable.prodMk (hJ.measurable.comp (T_cont n).measurable)
    refine ⟨q,?_,?_⟩
    · change ((p : Measure D).map G) H = 1
      rw [Measure.map_apply hG hH.isClosed.measurableSet]
      have hsub : G ⁻¹' H = univ := eq_univ_of_forall fun z =>
        ⟨(z,T n z),graphT_sub_H0 n (mem_range_self z),rfl⟩
      rw [hsub,measure_univ]
    · change ((p : Measure D).map G).real (graphOf E) = _
      simp only [measureReal_def,Measure.map_apply hG hE]
      have he : G ⁻¹' graphOf E = {z | wrap n z.1}ᶜ := by
        ext z
        exact (hJE z (T n z)).symm.trans (twoEZero_graph_iff n z)
      rw [he,← measureReal_def,probReal_compl_eq_one_sub (wrap_clopen n).1.measurableSet,wrap_mass p n (hp n)]
  · exact no_perfect_agreement E hE J hJ hJi hJE μ

/-- The optimal compact-allowance score is exactly one but is not
a maximum when the given Borel equivalence is nonsmooth. -/
theorem nonsmooth_compact_agreement_nonattainment (E : Setoid X)
    (hE : MeasurableSet (graphOf E)) (hns : ¬ Smooth E) :
    ∃ (μ : ProbabilityMeasure X) (H : Set (X × X)),
      NullSingletonClass (μ : Measure X) ∧ IsCompact H ∧
      (∀ n : ℕ, ∃ q : CompactQuotaLaw μ μ, q.measure H = 1 ∧
        q.measure.real (graphOf E) = 1 - ((2 : ℝ)^n)⁻¹) ∧
      sSup {v : ℝ | ∃ q : CompactQuotaLaw μ μ, q.measure H = 1 ∧
        q.measure.real (graphOf E) = v} = 1 ∧
      ¬ ∃ v, IsGreatest {w : ℝ | ∃ q : CompactQuotaLaw μ μ, q.measure H = 1 ∧
        q.measure.real (graphOf E) = w} v := by
  obtain ⟨j,hj,hred⟩ : ∃ j : Tape → X, IsClosedEmbedding j ∧
      (∀ z w, TauCeti.eZero z w ↔ E (j z) (j w)) := by
    rcases (hkl_dichotomy E hE.analyticSet hE.compl.analyticSet).1 with hs | hb
    · exact (hns hs).elim
    · exact hb
  obtain ⟨μ,H,hμ,hH,hseq,hlt⟩ :=
    compact_nonattainment_of_eZero_reduction E hE j hj.continuous hj.injective hred
  let V := {v : ℝ | ∃ q : CompactQuotaLaw μ μ, q.measure H = 1 ∧ q.measure.real (graphOf E) = v}
  have hn : V.Nonempty := ⟨_,hseq 0⟩
  have hub : ∀ a ∈ V, a ≤ 1 := by
    rintro a ⟨q,_,rfl⟩
    exact measureReal_le_one
  have hi : BddAbove V := ⟨1,hub⟩
  have hlim : Tendsto (fun n => 1 - ((2 : ℝ)^n)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub invpow_tendsto
  have hv : sSup V = 1 := le_antisymm (csSup_le hn hub)
    (le_of_tendsto' hlim fun n => le_csSup hi (hseq n))
  refine ⟨μ,H,hμ,hH,hseq,hv,?_⟩
  rintro ⟨v,⟨q,hq,rfl⟩,hv'⟩
  have hl : 1 ≤ q.measure.real (graphOf E) := by
    rw [← hv]
    exact csSup_le hn hv'
  exact (not_lt_of_ge hl) (hlt q hq)

/-- Printed (4) implies smoothness, using the compact nonattainment witness,
not the independently proved ordinary-price-gap converse. -/
theorem smooth_of_compact_allowed_attainment (E : Setoid X)
    (hE : MeasurableSet (graphOf E))
    (ha : ∀ (μ : ProbabilityMeasure X) (H : Set (X × X)),
      NullSingletonClass (μ : Measure X) → IsCompact H →
      (∃ q : CompactQuotaLaw μ μ, q.measure H = 1) →
      ∃ v, IsGreatest {w : ℝ | ∃ q : CompactQuotaLaw μ μ, q.measure H = 1 ∧
        q.measure.real (graphOf E) = w} v) : Smooth E := by
  by_contra h
  obtain ⟨μ,H,hμ,hH,hs,_,hn⟩ := nonsmooth_compact_agreement_nonattainment E hE h
  obtain ⟨q,hq,_⟩ := hs 0
  exact hn (ha μ H hμ hH ⟨q,hq⟩)

/-- The compatibility condition keeps the topology used for compactness
and the Borel probabilities fixed while allowing any chosen metric on pairs. -/
theorem compact_allowed_is_one_lipschitz_zero_moment
    (d : MetricSpace (X × X))
    (hd : d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (X × X)))
    (H : Set (X × X)) (hH : IsCompact H) (hne : H.Nonempty) :
    ∃ F : X × X → ℝ,
      @LipschitzWith (X × X) ℝ d.toPseudoMetricSpace.toPseudoEMetricSpace _ 1 F ∧
      (∀ z, 0 ≤ F z ∧ F z ≤ 1) ∧
      (∀ q : ProbabilityMeasure (X × X), (∫ z, F z ∂(q : Measure (X × X))) = 0 ↔
        (q : Measure (X × X)) H = 1) := by
  let F (z : X × X) := min 1 (@Metric.infDist (X × X) d.toPseudoMetricSpace z H)
  have hLip : @LipschitzWith (X × X) ℝ d.toPseudoMetricSpace.toPseudoEMetricSpace _ 1 F :=
    @LipschitzWith.const_min (X × X) d.toPseudoMetricSpace.toPseudoEMetricSpace _ 1
      (@Metric.lipschitz_infDist_pt (X × X) d.toPseudoMetricSpace H) 1
  have hcont : Continuous F := by
    have h := @LipschitzWith.continuous (X × X) ℝ d.toPseudoMetricSpace.toPseudoEMetricSpace _ 1 F hLip
    rwa [show d.toPseudoMetricSpace.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (X × X)) from hd] at h
  have hnon (z : X × X) : 0 ≤ F z := le_min zero_le_one (@Metric.infDist_nonneg _ d.toPseudoMetricSpace H z)
  have hbd (z : X × X) : F z ≤ 1 := min_le_left _ _
  have hz (z : X × X) : F z = 0 ↔ z ∈ H := by
    have hh := @Metric.mem_closure_iff_infDist_zero (X × X) d.toPseudoMetricSpace H z hne
    rw [hd,hH.isClosed.closure_eq] at hh
    have he : min 1 (@Metric.infDist (X × X) d.toPseudoMetricSpace z H) = 0 ↔
        @Metric.infDist (X × X) d.toPseudoMetricSpace z H = 0 := by
      by_cases h : @Metric.infDist (X × X) d.toPseudoMetricSpace z H ≤ 1
      · rw [min_eq_right h]
      · rw [min_eq_left (le_of_not_ge h)]
        exact ⟨fun h' => (one_ne_zero h').elim,fun h' => (h (h' ▸ zero_le_one)).elim⟩
    exact he.trans hh.symm
  refine ⟨F,hLip,fun z => ⟨hnon z,hbd z⟩,?_⟩
  intro p
  have hI := Integrable.of_bound (μ := (p : Measure (X × X))) hcont.measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hnon z)]
      exact hbd z)
  rw [integral_eq_zero_iff_of_nonneg hnon hI]
  constructor
  · intro h
    have hh : ∀ᵐ z ∂(p : Measure (X × X)), z ∈ H :=
      h.mono fun z hF => (hz z).mp hF
    exact (prob_compl_eq_zero_iff hH.isClosed.measurableSet).mp (ae_iff.mp hh)
  · intro hh
    exact (ae_mem_of_mass_one hH.isClosed.measurableSet hh).mono fun z h => (hz z).mpr h

/-- Printed (3) implies (4); in fact this implication does not need
the identical/diffuse restriction on the marginals. -/
theorem compact_allowed_attainment_of_lipschitz_zero_attainment
    (E : Setoid X) (d : MetricSpace (X × X))
    (hd : d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (X × X)))
    (ha : ∀ (μ ν : ProbabilityMeasure X) (F : X × X → ℝ) (C : ℝ),
      @LipschitzWith (X × X) ℝ d.toPseudoMetricSpace.toPseudoEMetricSpace _ 1 F →
      (∀ z, 0 ≤ F z ∧ F z ≤ C) →
      (∃ q : CompactQuotaLaw μ ν, (∫ z, F z ∂q.measure) = 0) →
      ∃ v, IsGreatest {w : ℝ | ∃ q : CompactQuotaLaw μ ν,
        (∫ z, F z ∂q.measure) = 0 ∧ q.measure.real (graphOf E) = w} v)
    (μ ν : ProbabilityMeasure X) (H : Set (X × X)) (hH : IsCompact H)
    (hq : ∃ q : CompactQuotaLaw μ ν, q.measure H = 1) :
    ∃ v, IsGreatest {w : ℝ | ∃ q : CompactQuotaLaw μ ν, q.measure H = 1 ∧
      q.measure.real (graphOf E) = w} v := by
  obtain ⟨p,hp⟩ := hq
  have hne : H.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,measure_empty] at hp
    exact zero_ne_one hp
  obtain ⟨F,hF,hb,he⟩ := compact_allowed_is_one_lipschitz_zero_moment d hd H hH hne
  obtain ⟨v,hv⟩ := ha μ ν F 1 hF hb ⟨p,(he p.val).mpr hp⟩
  have htest (q : CompactQuotaLaw μ ν) : (∫ z, F z ∂q.measure) = 0 ↔ q.measure H = 1 :=
    he q.val
  simp only [htest] at hv
  exact ⟨v,hv⟩

omit [PolishSpace X] [BorelSpace X] in
/-- Printed (2) implies (3) by specializing the entire family to one
continuous moment. The displayed hypothesis ranges over all finite or
infinite families in the universe of the chosen index lift. -/
theorem lipschitz_zero_attainment_of_continuous_moments
    (E : Setoid X) (d : MetricSpace (X × X))
    (hd : d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (X × X)))
    (ha : ∀ (I : Type*) (μ ν : ProbabilityMeasure X) (F : I → X × X → ℝ) (C r : I → ℝ),
      (∀ i, Continuous (F i)) → (∀ i z, |F i z| ≤ C i) →
      (∃ q : CompactQuotaLaw μ ν, ∀ i, (∫ z, F i z ∂q.measure) = r i) →
      ∃ v, IsGreatest {w : ℝ | ∃ q : CompactQuotaLaw μ ν,
        (∀ i, (∫ z, F i z ∂q.measure) = r i) ∧ q.measure.real (graphOf E) = w} v)
    (μ ν : ProbabilityMeasure X) (F : X × X → ℝ) (C : ℝ) (L : NNReal)
    (hF : @LipschitzWith (X × X) ℝ d.toPseudoMetricSpace.toPseudoEMetricSpace _ L F)
    (hb : ∀ z, 0 ≤ F z ∧ F z ≤ C)
    (hq : ∃ q : CompactQuotaLaw μ ν, (∫ z, F z ∂q.measure) = 0) :
    ∃ v, IsGreatest {w : ℝ | ∃ q : CompactQuotaLaw μ ν,
      (∫ z, F z ∂q.measure) = 0 ∧ q.measure.real (graphOf E) = w} v := by
  have hf : Continuous F := by
    have h := @LipschitzWith.continuous (X × X) ℝ d.toPseudoMetricSpace.toPseudoEMetricSpace _ L F hF
    rwa [show d.toPseudoMetricSpace.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (X × X)) from hd] at h
  obtain ⟨q,hq⟩ := hq
  obtain ⟨v,hv⟩ := ha (ULift Unit) μ ν (fun _ => F) (fun _ => C) (fun _ => 0)
    (fun _ => hf) (fun _ z => by rw [abs_of_nonneg (hb z).1]; exact (hb z).2) ⟨q,fun _ => hq⟩
  refine ⟨v,?_,?_⟩
  · obtain ⟨w,hF',ho⟩ := hv.1
    exact ⟨w,hF' ⟨()⟩,ho⟩
  · intro w hw
    obtain ⟨q',hq',ho⟩ := hw
    exact hv.2 ⟨q',fun _ => hq',ho⟩

/-- Consequently (3) forces smoothness already on the narrower subclass
of one-Lipschitz tests. This uses only (3) → (4) → (1). -/
theorem smooth_of_lipschitz_zero_attainment (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (d : MetricSpace (X × X))
    (hd : d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (X × X)))
    (ha : ∀ (μ ν : ProbabilityMeasure X) (F : X × X → ℝ) (C : ℝ),
      @LipschitzWith (X × X) ℝ d.toPseudoMetricSpace.toPseudoEMetricSpace _ 1 F →
      (∀ z, 0 ≤ F z ∧ F z ≤ C) →
      (∃ q : CompactQuotaLaw μ ν, (∫ z, F z ∂q.measure) = 0) →
      ∃ v, IsGreatest {w : ℝ | ∃ q : CompactQuotaLaw μ ν,
        (∫ z, F z ∂q.measure) = 0 ∧ q.measure.real (graphOf E) = w} v) : Smooth E :=
  smooth_of_compact_allowed_attainment E hE fun μ H _ hH hq =>
    compact_allowed_attainment_of_lipschitz_zero_attainment E d hd ha μ μ H hH hq

end Ambient
end InvariantsUniversality.Transport.E0CompactConverse
