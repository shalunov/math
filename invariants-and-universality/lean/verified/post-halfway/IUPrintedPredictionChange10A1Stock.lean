module

public import IUCountableObservationQuantile10A1Stock
public import IUObservationBayesEnergy10A1Stock
import all IUCountableObservationQuantile10A1Stock
import all IUObservationBayesEnergy10A1Stock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
open Set Filter MeasureTheory
open scoped ENNReal Topology MeasureTheory Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.PredictionChange

variable {W B V Z : Type*} {m0 : MeasurableSpace W}
  [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace Z]

def observationPrefix (F : W→Z) (B₀ : W→B) (X : ℕ→W→V) (n : ℕ) :
    W→Z×(B×(Fin n→V)) :=
  fun w=>(F w,B₀ w,fun i=>X i w)

def observationFull (F : W→Z) (B₀ : W→B) (X : ℕ→W→V) :
    W→Z×(B×(ℕ→V)) := fun w=>(F w,B₀ w,fun i=>X i w)

theorem observationPrefix_measurable {F : W→Z} {B₀ : W→B} {X : ℕ→W→V}
    (hF : Measurable F) (hB : Measurable B₀) (hX : ∀ n,Measurable (X n)) (n : ℕ) :
    Measurable (observationPrefix F B₀ X n) :=
  hF.prodMk (hB.prodMk (Measurable.of_eval (fun i=>hX i)))

theorem observationPrefix_comap_mono (F : W→Z) (B₀ : W→B) (X : ℕ→W→V) {i j : ℕ}
    (hij : i≤j) :
    (inferInstance : MeasurableSpace (Z×(B×(Fin i→V)))).comap (observationPrefix F B₀ X i)≤
      (inferInstance : MeasurableSpace (Z×(B×(Fin j→V)))).comap (observationPrefix F B₀ X j) := by
  let T : (Z×(B×(Fin j→V)))→(Z×(B×(Fin i→V))) :=
    fun a=>(a.1,a.2.1,fun k=>a.2.2 (Fin.castLE hij k))
  have hT : Measurable T := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (Measurable.of_eval (fun k=>(measurable_pi_apply (Fin.castLE hij k)).comp
      (measurable_snd.comp measurable_snd))))
  intro U hU
  obtain ⟨H,hH,rfl⟩ := hU
  exact ⟨T ⁻¹' H,hT hH,rfl⟩

def observationFiltration (F : W→Z) (B₀ : W→B) (X : ℕ→W→V)
    (hF : Measurable F) (hB : Measurable B₀) (hX : ∀ n,Measurable (X n)) : Filtration ℕ m0 where
  seq n := (inferInstance : MeasurableSpace (Z×(B×(Fin n→V)))).comap (observationPrefix F B₀ X n)
  mono' _ _ h := observationPrefix_comap_mono F B₀ X h
  le' n := (observationPrefix_measurable hF hB hX n).comap_le

theorem observationFiltration_digit {F : W→Z} {B₀ : W→B} {X : ℕ→W→V}
    (hF : Measurable F) (hB : Measurable B₀) (hX : ∀ n,Measurable (X n)) (n : ℕ) :
    Measurable[observationFiltration F B₀ X hF hB hX (n+1)] (X n) := by
  let T : Z×(B×(Fin (n+1)→V))→V := fun a=>a.2.2 (Fin.last n)
  have hT : Measurable T := (measurable_pi_apply (Fin.last n)).comp
    (measurable_snd.comp measurable_snd)
  exact hT.comp (Measurable.of_comap_le le_rfl)

theorem observationFiltration_full {F : W→Z} {B₀ : W→B} {X : ℕ→W→V}
    (hF : Measurable F) (hB : Measurable B₀) (hX : ∀ n,Measurable (X n)) :
    Measurable[⨆ n,observationFiltration F B₀ X hF hB hX n] (observationFull F B₀ X) := by
  let L := observationFiltration F B₀ X hF hB hX
  have hG : Measurable[L 0] (observationPrefix F B₀ X 0) := Measurable.of_comap_le le_rfl
  have hF' : Measurable[⨆ n,L n] F :=
    (measurable_fst.comp hG).mono (le_iSup (fun n=>L n) 0) le_rfl
  have hB' : Measurable[⨆ n,L n] B₀ :=
    ((measurable_fst.comp measurable_snd).comp hG).mono (le_iSup (fun n=>L n) 0) le_rfl
  have hX' (n : ℕ) : Measurable[⨆ n,L n] (X n) :=
    (observationFiltration_digit hF hB hX n).mono (le_iSup (fun n=>L n) (n+1)) le_rfl
  let _ : MeasurableSpace W := ⨆ n,L n
  exact hF'.prodMk (hB'.prodMk (Measurable.of_eval hX'))

theorem comap_le_of_measurable_readback {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {f : W→S} {g : W→T} {read : T→S} (hr : Measurable read) (he : f=read ∘ g) :
    (inferInstance : MeasurableSpace S).comap f≤(inferInstance : MeasurableSpace T).comap g := by
  intro E hE
  obtain ⟨U,hU,rfl⟩ := hE
  refine ⟨read ⁻¹' U,hr hU,?_⟩
  rw [he]
  rfl

theorem observationPrefix_joint_comap {Y : Type*} [MeasurableSpace Y]
    (F : W→Z) (G : W→Y) (B₀ : W→B) (X : ℕ→W→V) (n : ℕ) :
    (inferInstance : MeasurableSpace ((Z×(B×(Fin n→V)))×Y)).comap
      (fun w=>(observationPrefix F B₀ X n w,G w))=
      (inferInstance : MeasurableSpace ((Z×Y)×(B×(Fin n→V)))).comap
        (observationPrefix (fun w=>(F w,G w)) B₀ X n) := by
  apply le_antisymm
  · refine comap_le_of_measurable_readback
      (read:=fun z : (Z×Y)×(B×(Fin n→V))=>((z.1.1,z.2),z.1.2)) ?_ rfl
    exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  · refine comap_le_of_measurable_readback
      (read:=fun z : (Z×(B×(Fin n→V)))×Y=>((z.1.1,z.2),z.1.2)) ?_ rfl
    exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)

theorem observationPrefix_swap_comap {Y : Type*} [MeasurableSpace Y]
    (F : W→Z) (G : W→Y) (B₀ : W→B) (X : ℕ→W→V) (n : ℕ) :
      (inferInstance : MeasurableSpace ((Z×Y)×(B×(Fin n→V)))).comap
        (observationPrefix (fun w=>(F w,G w)) B₀ X n)=
      (inferInstance : MeasurableSpace ((Y×Z)×(B×(Fin n→V)))).comap
        (observationPrefix (fun w=>(G w,F w)) B₀ X n) := by
  apply le_antisymm
  · exact comap_le_of_measurable_readback (read:=Prod.map Prod.swap id)
      (measurable_swap.prodMap measurable_id) rfl
  · exact comap_le_of_measurable_readback (read:=Prod.map Prod.swap id)
      (measurable_swap.prodMap measurable_id) rfl


variable {μ : Measure W} [IsFiniteMeasure μ] [Fintype V] [MeasurableSingletonClass V]

def conditionalDigit (μ : Measure W) (L : Filtration ℕ m0) (X : ℕ→W→V)
    (n : ℕ) (v : V) : W→ℝ := μ[eventMark (X n ⁻¹' {v}) | L n]

def digitDistance (μ : Measure W) (L M : Filtration ℕ m0) (X : ℕ→W→V)
    (n : ℕ) (w : W) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ v : V,(conditionalDigit μ L X n v w-conditionalDigit μ M X n v w)^2)

theorem ennreal_tsum_finite_of_tail_dominated {f g : ℕ→ℝ≥0∞} (hF : ∀ n,f n<∞)
    (hG : (∑' n,g n)<∞) {N : ℕ} (h : ∀ n≥N,f n≤g n) : (∑' n,f n)<∞ := by
  let first (n : ℕ) := if n<N then f n else 0
  have hfirst : (∑' n,first n)<∞ := by
    rw [tsum_eq_sum (s:=Finset.range N) (fun n hn=>by simp [first,show ¬n<N from fun h=>hn (Finset.mem_range.mpr h)])]
    exact ENNReal.sum_lt_top.mpr (fun n hn=>by simpa [first,Finset.mem_range.mp hn] using hF n)
  have he (n : ℕ) : f n≤first n+g n := by
    by_cases hn : n∈Finset.range N
    · simp [first,Finset.mem_range.mp hn]
    · simpa [first,show ¬n<N from fun h=>hn (Finset.mem_range.mpr h)] using h n (by simpa [Finset.mem_range,not_lt] using hn)
  refine (ENNReal.tsum_le_tsum he).trans_lt ?_
  rw [ENNReal.tsum_add]
  exact ENNReal.add_lt_top.mpr ⟨hfirst,hG⟩

theorem one_graph_refinement_finite [MeasurableEq Z] {F G : W→Z} {B₀ : W→B} {X : ℕ→W→V}
    (hF : Measurable F) (hG : Measurable G) (hB : Measurable B₀) (hX : ∀ n,Measurable (X n))
    {g : Z→Z} (hg : Measurable g)
    {recover : (Z×(B×(ℕ→V)))→Z} (hRec : Measurable recover)
    (hrecover : G=ᵐ[μ] recover ∘ observationFull F B₀ X) :
    let L := observationFiltration F B₀ X hF hB hX
    let M := observationFiltration (fun w=>(F w,G w)) B₀ X (hF.prodMk hG) hB hX
    ∀ᵐ w ∂μ,G w=g (F w)→(∑' n,digitDistance μ M L X n w)<∞ := by
  dsimp only
  let L := observationFiltration F B₀ X hF hB hX
  let M := observationFiltration (fun w=>(F w,G w)) B₀ X (hF.prodMk hG) hB hX
  let E : Set W := {w | G w=g (F w)}
  let E' : Set W := {w | recover (observationFull F B₀ X w)=g (F w)}
  let f := eventMark E
  let f' := eventMark E'
  let infolimit : MeasurableSpace W := ⨆ n,L n
  have hm : infolimit≤m0 := iSup_le (fun n=>L.le n)
  have hE : @MeasurableSet W m0 E := measurableSet_eq_fun hG (hg.comp hF)
  have hG' : Measurable[infolimit] (recover ∘ observationFull F B₀ X) :=
    hRec.comp (observationFiltration_full hF hB hX)
  have hF' : Measurable[infolimit] F :=
    measurable_fst.comp (observationFiltration_full hF hB hX)
  have hE' : MeasurableSet[infolimit] E' := measurableSet_eq_fun hG' (hg.comp hF')
  have hef : f=ᵐ[μ] f' := by
    filter_upwards [hrecover] with w hw
    have hmE : w∈E↔w∈E' := by change (G w=g (F w))↔_; rw [hw]; rfl
    by_cases h : w∈E
    · simp [f,f',eventMark,h,hmE.mp h]
    · have h' : w∉E' := fun he=>h (hmE.mpr he)
      simp [f,f',eventMark,h,h']
  have hC : μ[f | infolimit]=ᵐ[μ] f := by
    refine (condExp_congr_ae hef).trans ((Filter.EventuallyEq.of_eq ?_).trans hef.symm)
    exact condExp_of_stronglyMeasurable hm
      (stronglyMeasurable_const.indicator hE')
      ((eventMark_memLp (μ:=μ) (hm E' hE')).integrable one_le_two)
  have hLim : ∀ᵐ w ∂μ,Tendsto (fun n=>μ[f | L n] w) atTop (𝓝 (f w)) := by
    filter_upwards [tendsto_ae_condExp (μ:=μ) (ℱ:=L) f,hC] with w hw he
    rwa [he] at hw
  have hEnergy := incrementEnergy_finite_ae L (eventMark_memLp (μ:=μ) hE)
  have hStep : ∀ᵐ w ∂μ,∀ n,G w=g (F w)→1/2≤μ[f | L n] w→
      digitDistance μ M L X n w ≤ENNReal.ofReal 4 * ENNReal.ofReal (incrementEnergy μ L f n w) := by
    rw [ae_all_iff]
    intro n
    have hin : Measurable[L (n+1)] (X n) := observationFiltration_digit hF hB hX n
    have H := conditional_vector_prediction_bound (μ:=μ) (observationPrefix_measurable hF hB hX n)
      hG (hg.comp measurable_fst) (X n) hin (L.le _) (L.mono (Nat.le_succ n))
    dsimp only at H
    rw [observationPrefix_joint_comap] at H
    filter_upwards [H] with w hw he hr
    have h := hw he hr
    change ENNReal.ofReal _≤_
    rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    exact ENNReal.ofReal_le_ofReal h
  filter_upwards [hLim,hEnergy,hStep] with w hl he hs hw
  have hw' : w∈E := hw
  have hl' : Tendsto (fun n=>μ[f | L n] w) atTop (𝓝 1) := by
    simpa [f,eventMark,hw'] using hl
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl'.eventually (eventually_gt_nhds (by norm_num : (1/2:ℝ)<1)))
  apply ennreal_tsum_finite_of_tail_dominated (f:=fun n=>digitDistance μ M L X n w)
    (g:=fun n=>ENNReal.ofReal 4 * ENNReal.ofReal (incrementEnergy μ L f n w)) (fun _=>ENNReal.ofReal_lt_top) (N:=N)
  · rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top he
  · intro n hn
    exact hs n hw (hN n hn).le

theorem countable_graph_refinement_finite [MeasurableEq Z] {F G : W→Z} {B₀ : W→B} {X : ℕ→W→V}
    (hF : Measurable F) (hG : Measurable G) (hB : Measurable B₀) (hX : ∀ n,Measurable (X n))
    {g : ℚ→Z→Z} (hg : ∀ q,Measurable (g q))
    {recover : (Z×(B×(ℕ→V)))→Z} (hRec : Measurable recover)
    (hrecover : G=ᵐ[μ] recover ∘ observationFull F B₀ X)
    (hCover : ∀ᵐ w ∂μ,∃ q,G w=g q (F w)) :
    let L := observationFiltration F B₀ X hF hB hX
    let M := observationFiltration (fun w=>(F w,G w)) B₀ X (hF.prodMk hG) hB hX
    ∀ᵐ w ∂μ,(∑' n,digitDistance μ M L X n w)<∞ := by
  have h := (ae_all_iff (μ:=μ)).2 (fun q=>one_graph_refinement_finite hF hG hB hX (hg q) hRec hrecover)
  filter_upwards [h,hCover] with w hw ⟨q,hq⟩
  exact hw q hq

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem digitDistance_triangle_tsum (μ : Measure W) (L M N : Filtration ℕ m0) (X : ℕ→W→V)
    (w : W) (hL : (∑' n,digitDistance μ M L X n w)<∞)
    (hN : (∑' n,digitDistance μ M N X n w)<∞) :
    (∑' n,digitDistance μ N L X n w)<∞ := by
  have he (n : ℕ) : digitDistance μ N L X n w ≤
      ENNReal.ofReal 2 * digitDistance μ M L X n w+
        ENNReal.ofReal 2 * digitDistance μ M N X n w := by
    unfold digitDistance
    rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ←ENNReal.ofReal_add (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    generalize (conditionalDigit μ N X n v w)=x
    generalize (conditionalDigit μ L X n v w)=y
    generalize (conditionalDigit μ M X n v w)=z
    nlinarith [sq_nonneg (x+y-2*z)]
  refine (ENNReal.tsum_le_tsum he).trans_lt ?_
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN⟩


/-- Abstract observation comparison with the original prefix predictions, using both
actual recovery functions in the limit and a countable Borel relation in the observation space. -/
theorem countable_borel_observation_prediction_change [StandardBorelSpace Z] [Nonempty Z]
    {F G : W→Z} {B₀ : W→B} {X : ℕ→W→V}
    (hF : Measurable F) (hG : Measurable G) (hB : Measurable B₀) (hX : ∀ n,Measurable (X n))
    {R : Z→Z→Prop} (hR : MeasurableSet {z : Z×Z | R z.1 z.2})
    (hEq : Equivalence R) (hCnt : ∀ z, {y | R z y}.Countable)
    (hAE : ∀ᵐ w ∂μ,R (F w) (G w))
    {recoverG recoverF : (Z×(B×(ℕ→V)))→Z} (hRecG : Measurable recoverG) (hRecF : Measurable recoverF)
    (hRG : G=ᵐ[μ] recoverG ∘ observationFull F B₀ X)
    (hRF : F=ᵐ[μ] recoverF ∘ observationFull G B₀ X) :
    ∀ᵐ w ∂μ,(∑' n,digitDistance μ
      (observationFiltration G B₀ X hG hB hX) (observationFiltration F B₀ X hF hB hX) X n w)<∞ := by
  let := upgradeStandardBorel Z
  have hg := countable_borel_observation_cover hF hG hR hCnt hAE
  have hf := countable_borel_observation_cover hG hF hR hCnt (hAE.mono (fun _ h=>hEq.symm h))
  obtain ⟨g,hgM,hgAE⟩ := hg
  obtain ⟨f,hfM,hfAE⟩ := hf
  have S := countable_graph_refinement_finite hF hG hB hX hgM hRecG hRG hgAE
  have T := countable_graph_refinement_finite hG hF hB hX hfM hRecF hRF hfAE
  let L := observationFiltration F B₀ X hF hB hX
  let N := observationFiltration G B₀ X hG hB hX
  let M := observationFiltration (fun w=>(F w,G w)) B₀ X (hF.prodMk hG) hB hX
  let M' := observationFiltration (fun w=>(G w,F w)) B₀ X (hG.prodMk hF) hB hX
  have e (n : ℕ) : (M n : MeasurableSpace W)=M' n := observationPrefix_swap_comap F G B₀ X n
  have hDist (n : ℕ) (w : W) : digitDistance μ M N X n w=digitDistance μ M' N X n w := by
    unfold digitDistance conditionalDigit
    rw [e n]
  change ∀ᵐ w ∂μ,(∑' n,digitDistance μ N L X n w)<∞
  filter_upwards [S,T] with w hs ht
  have hT : (∑' n,digitDistance μ M N X n w)<∞ := by
    simp_rw [hDist]
    exact ht
  exact digitDistance_triangle_tsum μ L M N X w hs hT

section ActualLabels

variable {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I]

omit [Fintype I] [Nonempty I] in
/-- Literal finite-label observation experiment. The input consists of the finite
prefix, the full sequence of finite digits, and the actual finite label. -/
theorem printed_change_of_observation_10_A_1 [StandardBorelSpace Z]
    (law : Measure ((B×(ℕ→V))×I)) [IsProbabilityMeasure law]
    (F G : ((B×(ℕ→V))×I)→Z) (hF : Measurable F) (hG : Measurable G)
    (R : Z→Z→Prop) (hR : MeasurableSet {z : Z×Z | R z.1 z.2})
    (hEq : Equivalence R) (hCnt : ∀ z, {y | R z y}.Countable)
    (hAE : ∀ᵐ w ∂law,R (F w) (G w))
    (recF recG : Z×(B×(ℕ→V))→I) (hMF : Measurable recF) (hMG : Measurable recG)
    (hRF : ∀ᵐ w ∂law,recF (F w,w.1)=w.2) (hRG : ∀ᵐ w ∂law,recG (G w,w.1)=w.2) :
    let B₀ := fun w : (B×(ℕ→V))×I=>w.1.1
    let X := fun (n : ℕ) (w : (B×(ℕ→V))×I)=>w.1.2 n
    let hB := measurable_fst.comp measurable_fst
    let hX := fun n=>(measurable_pi_apply n).comp (measurable_snd.comp measurable_fst)
    ∀ᵐ w ∂law,(∑' n,digitDistance law
      (observationFiltration G B₀ X hG hB hX) (observationFiltration F B₀ X hF hB hX) X n w)<∞ := by
  let _ : Nonempty Z := (nonempty_of_isProbabilityMeasure law).map F
  let recoverG (u : Z×(B×(ℕ→V))) := G (u.2,recF u)
  let recoverF (u : Z×(B×(ℕ→V))) := F (u.2,recG u)
  have hRecG : Measurable recoverG := hG.comp (measurable_snd.prodMk hMF)
  have hRecF : Measurable recoverF := hF.comp (measurable_snd.prodMk hMG)
  dsimp only
  apply countable_borel_observation_prediction_change hF hG _ _ hR hEq hCnt hAE hRecG hRecF
  · filter_upwards [hRF] with w hw
    change G w=G (w.1,recF (F w,w.1))
    rw [hw]
  · filter_upwards [hRG] with w hw
    change F w=F (w.1,recG (G w,w.1))
    rw [hw]


omit [Fintype V] [MeasurableSingletonClass V] in
theorem finite_label_recovery_from_uniqueness [MeasurableEq Z]
    (law : Measure ((B×(ℕ→V))×I))
    {O : ((B×(ℕ→V))×I)→Z} (hO : Measurable O)
    (hUniq : ∀ᵐ w ∂law,∀ j : I,O (w.1,j)=O w→j=w.2) :
    ∃ decoder : Z×(B×(ℕ→V))→I, Measurable decoder ∧ ∀ᵐ w ∂law,decoder (O w,w.1)=w.2 := by
  let C (i : I) : Set (Z×(B×(ℕ→V))) := {z | O (z.2,i)=z.1}
  let D (i : I) := C i ∩ ⋂ j : I,⋂ (_ : j≠i),(C j)ᶜ
  let i₀ : I := Classical.choice inferInstance
  have hC (i : I) : MeasurableSet (C i) :=
    measurableSet_eq_fun (hO.comp (measurable_snd.prodMk measurable_const)) measurable_fst
  have hD (i : I) : MeasurableSet (D i) :=
    (hC i).inter (MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>(hC j).compl)
  have hDisj {u : Z×(B×(ℕ→V))} {i j : I} (hi : u∈D i) (hj : u∈D j) : i=j := by
    by_contra h
    exact (mem_iInter.mp (mem_iInter.mp hj.2 i) h) hi.1
  let decoder (u : Z×(B×(ℕ→V))) : I := if h : ∃ i,u∈D i then h.choose else i₀
  have e (i : I) : decoder ⁻¹' {i}=D i ∪ (if i₀=i then (⋃ j,D j)ᶜ else ∅) := by
    ext u
    change (decoder u=i)↔u∈D i ∪ (if i₀=i then (⋃ j,D j)ᶜ else ∅)
    by_cases hu : ∃ j,u∈D j
    · have hU : u∈⋃ j,D j := mem_iUnion.mpr hu
      have hRest : u∉(if i₀=i then (⋃ j,D j)ᶜ else ∅) := by
        split
        · exact fun h=>h hU
        · exact Set.notMem_empty _
      have he : decoder u=hu.choose := dite_eq_left hu
      rw [he,mem_union]
      exact ⟨fun h=>Or.inl (h ▸ hu.choose_spec),fun h=>h.elim (hDisj hu.choose_spec)
        (fun h'=>False.elim (hRest h'))⟩
    · have hRest : u∈(⋃ j,D j)ᶜ := fun h=>hu (mem_iUnion.mp h)
      have hi : u∉D i := fun h=>hu ⟨i,h⟩
      have he : decoder u=i₀ := dite_eq_right hu
      rw [he]
      by_cases h : i₀=i
      · rw [ite_eq_left h,mem_union,h]
        exact ⟨fun _=>Or.inr hRest,fun _=>rfl⟩
      · rw [ite_eq_right h,mem_union]
        exact ⟨fun he=>False.elim (h he),fun he=>he.elim (fun k=>False.elim (hi k)) (fun k=>False.elim k)⟩
  refine ⟨decoder,measurable_to_countable' (fun i=>?_ ),?_⟩
  · rw [e]
    apply (hD i).union
    split
    · exact (MeasurableSet.iUnion hD).compl
    · exact MeasurableSet.empty
  · filter_upwards [hUniq] with w hw
    have hwD : (O w,w.1)∈D w.2 := by
      refine ⟨?_,mem_iInter.mpr fun j=>mem_iInter.mpr fun hj=>?_⟩
      · change O (w.1,w.2)=O w
        rfl
      · exact fun h=>hj (hw j h)
    have h : ∃ j,(O w,w.1)∈D j := ⟨w.2,hwD⟩
    have he : decoder (O w,w.1)=h.choose := dite_eq_left h
    exact he.trans (hDisj h.choose_spec hwD)

theorem printed_change_of_observation_10_A_1_with_unique_finite_labels [StandardBorelSpace Z]
    (law : Measure ((B×(ℕ→V))×I)) [IsProbabilityMeasure law]
    (F G : ((B×(ℕ→V))×I)→Z) (hF : Measurable F) (hG : Measurable G)
    (R : Z→Z→Prop) (hR : MeasurableSet {z : Z×Z | R z.1 z.2})
    (hEq : Equivalence R) (hCnt : ∀ z, {y | R z y}.Countable)
    (hAE : ∀ᵐ w ∂law,R (F w) (G w))
    (hUF : ∀ᵐ w ∂law,∀ j : I,F (w.1,j)=F w→j=w.2)
    (hUG : ∀ᵐ w ∂law,∀ j : I,G (w.1,j)=G w→j=w.2) :
    let B₀ := fun w : (B×(ℕ→V))×I=>w.1.1
    let X := fun (n : ℕ) (w : (B×(ℕ→V))×I)=>w.1.2 n
    let hB := measurable_fst.comp measurable_fst
    let hX := fun n=>(measurable_pi_apply n).comp (measurable_snd.comp measurable_fst)
    ∀ᵐ w ∂law,(∑' n,digitDistance law
      (observationFiltration G B₀ X hG hB hX) (observationFiltration F B₀ X hF hB hX) X n w)<∞ := by
  let := upgradeStandardBorel Z
  obtain ⟨recF,hMF,hRF⟩ := finite_label_recovery_from_uniqueness law hF hUF
  obtain ⟨recG,hMG,hRG⟩ := finite_label_recovery_from_uniqueness law hG hUG
  exact printed_change_of_observation_10_A_1 law F G hF hG R hR hEq hCnt hAE recF recG hMF hMG hRF hRG

end ActualLabels

end InvariantsUniversality.InvariantChoice.PredictionChange
end


#print axioms InvariantsUniversality.InvariantChoice.PredictionChange.printed_change_of_observation_10_A_1

#print axioms InvariantsUniversality.InvariantChoice.PredictionChange.printed_change_of_observation_10_A_1_with_unique_finite_labels
