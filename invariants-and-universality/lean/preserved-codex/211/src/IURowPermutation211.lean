import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! Least-Supports.tex 65–67, 143–147. The permutation joins on a single array. -/
open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal symmDiff Topology
noncomputable section
namespace InvariantsUniversality.RowPermutation

abbrev Window := Finset ℕ
abbrev Perm := Equiv.Perm ℕ
variable {κ : Type*} {part : ℕ → κ} {U D F S T : Window} {σ : Perm}

/-- Disjoint transpositions pairing each source in D with a fresh row outside U. -/
structure Swaps (part : ℕ → κ) (U D : Window) (σ : Perm) : Prop where
  back : Involutive σ
  within : ∀ i, part (σ i) = part i
  fresh : ∀ i ∈ D, σ i ∉ U
  only : ∀ i, i ∉ D → σ i ∉ D → σ i = i

lemma Swaps.fixes (h : Swaps part U D σ) {i} (hi : i ∈ U) (hd : i ∉ D) : σ i = i :=
  h.only i hd fun e => h.fresh _ e (by rwa [h.back i])

lemma Swaps.finite (h : Swaps part U D σ) : {i | σ i ≠ i}.Finite := by
  apply (D ∪ D.image σ).finite_toSet.subset
  intro i hi
  by_cases e : i ∈ D
  · exact Finset.mem_union_left _ e
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨σ i, by_contra fun n => hi (h.only i e n), h.back i⟩)

theorem make_swaps (inf : ∀ i, {j | part j = part i}.Infinite) (sub : D ⊆ U) :
    ∃ σ, Swaps part U D σ := by
  induction D using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,by simp,fun _ _ _ => rfl⟩
  | @insert a D ha ih =>
    obtain ⟨σ,h⟩ := ih ((Finset.subset_insert ..).trans sub)
    obtain ⟨b,hb,hout⟩ := (inf a).exists_notMem_finset (U ∪ D.image σ)
    have bu : b ∉ U := fun e => hout (Finset.mem_union_left _ e)
    have au := sub (Finset.mem_insert_self a D)
    have ab : a ≠ b := fun e => bu (e ▸ au)
    have fa := h.fixes au ha
    have fb : σ b = b := h.only b (fun e => bu (sub (Finset.mem_insert_of_mem e)))
      fun e => hout (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ b,e,h.back b⟩))
    let τ := (Equiv.swap a b).trans σ
    have ta : τ a = b := by simp [τ,fb]
    have tb : τ b = a := by simp [τ,fa]
    have rest (i) (ia : i ≠ a) (ib : i ≠ b) : τ i = σ i :=
      congrArg σ (Equiv.swap_apply_of_ne_of_ne ia ib)
    refine ⟨τ,?_,?_,?_,?_⟩
    · intro i
      by_cases ia : i = a
      · rw [ia,ta,tb]
      by_cases ib : i = b
      · rw [ib,tb,ta]
      rw [rest i ia ib, rest _ (by simpa [fa] using σ.injective.ne ia)
        (by simpa [fb] using σ.injective.ne ib), h.back]
    · intro i
      by_cases ia : i = a
      · rw [ia,ta]; exact hb
      by_cases ib : i = b
      · rw [ib,tb]; exact Eq.symm hb
      rw [rest i ia ib,h.within]
    · intro i hi
      by_cases ia : i = a
      · rw [ia,ta]; exact bu
      rw [rest i ia (fun e => bu (e ▸ sub hi))]
      exact h.fresh i ((Finset.mem_insert.mp hi).resolve_left ia)
    · intro i hi ht
      have ia : i ≠ a := fun e => hi (e ▸ Finset.mem_insert_self ..)
      have ib : i ≠ b := by rintro rfl; exact ht (by rw [tb]; simp)
      rw [rest i ia ib] at ht ⊢
      exact h.only i (fun e => hi (Finset.mem_insert_of_mem e))
        (fun e => ht (Finset.mem_insert_of_mem e))

structure Apart (F S T : Window) (σ : Perm) : Prop where
  fixed : ∀ i ∈ F, σ i = i
  disjoint : Disjoint (S \ F) ((T \ F).image σ)

lemma Swaps.apart {W : Window} (h : Swaps part (W ∪ F) (W \ F) σ)
    (hs : S ⊆ W) (ht : T ⊆ W) : Apart F S T σ := by
  refine ⟨fun i hi => h.fixes (Finset.mem_union_right _ hi) (by simp [hi]), ?_⟩
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi'
  exact h.fresh j (Finset.mem_sdiff.mpr ⟨ht (Finset.mem_sdiff.mp hj).1,(Finset.mem_sdiff.mp hj).2⟩)
    (Finset.mem_union_left _ (hs (Finset.mem_sdiff.mp hi).1))

abbrev C := ℕ → Bool
abbrev Ω := ℕ → C
abbrev Read (S : Window) := S → C
abbrev rowLaw : Measure C := Measure.infinitePi
  (fun _ : ℕ => bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩)
abbrev μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => rowLaw)
abbrev headLaw (F : Window) : Measure (Read F) := Measure.pi (fun _ : F => rowLaw)

def act (σ : Perm) (x : Ω) : Ω := fun i => x (σ i)
def pin (F : Window) (u : Read F) (x : Ω) : Ω :=
  fun i => if hi : i ∈ F then u ⟨i,hi⟩ else x i

lemma head_pin (u : Read F) (x : Ω) : F.restrict (pin F u x) = u := by
  funext i
  simp [Finset.restrict,pin,i.property]

lemma head_act (h : Apart F S T σ) (x : Ω) : F.restrict (act σ x) = F.restrict x := by
  funext i
  exact congrArg x (h.fixed i i.property)

@[fun_prop] lemma act_meas (σ : Perm) : Measurable (act σ) :=
  .of_eval fun _ => measurable_pi_apply _

@[fun_prop] lemma pin_meas {α : Type*} [MeasurableSpace α] {u : α → Read F} {x : α → Ω}
    (hu : Measurable u) (hx : Measurable x) : Measurable fun a => pin F (u a) (x a) := by
  refine .of_eval fun i => ?_
  by_cases hi : i ∈ F
  · simpa only [pin,hi,dite_true] using (hu.eval (a := ⟨i,hi⟩))
  · simpa only [pin,hi,dite_false] using (hx.eval (a := i))

lemma act_law (σ : Perm) : μ.map (act σ) = μ :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => rowLaw) σ.injective

lemma coords : iIndepFun (fun i (x : Ω) => x i) μ :=
  iIndepFun_infinitePi (X := fun _ : ℕ => @id C) (fun _ => measurable_id)

lemma head_law (F : Window) : μ.map F.restrict = headLaw F :=
  Measure.infinitePi_map_restrict _

lemma pin_act (h : Apart F S T σ) (u : Read F) (x : Ω) :
    act σ (pin F u x) = pin F u (act σ x) := by
  funext i
  by_cases hi : i ∈ F
  · simp [act,pin,h.fixed i hi,hi]
  · have ni : σ i ∉ F := fun e => hi (σ.injective (h.fixed _ e) ▸ e)
    simp [act,pin,ni,hi]

/-- Conditional product for an assigned head. The remaining rows stay i.i.d. -/
def given (F : Window) (u : Read F) := μ.map (pin F u)

@[fun_prop] lemma pin_m (u : Read F) : Measurable (pin F u) := pin_meas measurable_const measurable_id

/-- The head contributes Dirac masses at the actual assigned rows. -/
theorem given_box (u : Read F) (W : Window) (B : ℕ → Set C) (m : ∀ i ∈ W, MeasurableSet (B i)) :
    given F u (Set.pi W B) = ∏ i ∈ W,
      (if hi : i ∈ F then Measure.dirac (u ⟨i,hi⟩) else rowLaw) (B i) := by
  let f (i : ℕ) (v : C) := if hi : i ∈ F then u ⟨i,hi⟩ else v
  have mf (i) : Measurable (f i) := by
    by_cases hi : i ∈ F
    · simp only [f,hi,dite_true]; exact measurable_const
    · simp only [f,hi,dite_false]; exact measurable_id
  have e : given F u = Measure.infinitePi (fun i => rowLaw.map (f i)) :=
    Measure.infinitePi_map_pi (fun _ => rowLaw) mf
  rw [e,Measure.infinitePi_pi _ m]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ F <;> simp [f,hi,Measure.map_const]

lemma given_act (h : Apart F S T σ) (u : Read F) : (given F u).map (act σ) = given F u := by
  have e : act σ ∘ pin F u = pin F u ∘ act σ := funext (pin_act h u)
  rw [given, Measure.map_map (act_meas _) (pin_m _), e,
    ← Measure.map_map (pin_m _) (act_meas _), act_law]

lemma independent {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {f : Ω → α} {g : Ω → β} {s t : Set ℕ} (dis : Disjoint s t)
    (mf : Measurable f) (mg : Measurable g) (df : DependsOn f s) (dg : DependsOn g t) :
    IndepFun f g μ := by
  classical
  let pad (w : Set ℕ) (v : w → C) : Ω := fun i => if hi : i ∈ w then v ⟨i,hi⟩ else default
  have mp (w) : Measurable (pad w) := by
    refine .of_eval fun i => ?_
    by_cases hi : i ∈ w
    · simp only [pad,hi,dite_true]; exact measurable_pi_apply _
    · simp only [pad,hi,dite_false]; exact measurable_const
  have fac {γ : Type} {k : Ω → γ} {w : Set ℕ} (d : DependsOn k w) :
      k = (k ∘ pad w) ∘ (fun x : Ω => fun i : w => x i) :=
    funext fun x => d fun i hi => by simp [pad,hi]
  rw [fac (k := f) (w := s) df, fac (k := g) (w := t) dg]
  exact (coords.indepFun_set s t dis (fun _ => measurable_pi_apply _)).comp
    (mf.comp (mp s)) (mg.comp (mp t))

/-- Joint law of the two restricted reads of one array with the same fixed head. -/
theorem window_law (h : Apart F S T σ) (u : Read F) :
    (given F u).map (fun x => (S.restrict x, T.restrict (act σ x))) =
      ((given F u).map S.restrict).prod ((given F u).map T.restrict) := by
  have mf := S.measurable_restrict (X := fun _ => C)
  have mg := T.measurable_restrict (X := fun _ => C)
  have ind : IndepFun (S.restrict ∘ pin F u) (T.restrict ∘ act σ ∘ pin F u) μ := by
    refine independent (s := ↑(S \ F)) (t := ↑((T \ F).image σ))
      (Finset.disjoint_coe.mpr h.disjoint) (mf.comp (pin_m _))
      (mg.comp ((act_meas _).comp (pin_m _))) ?_ ?_
    · intro x y e
      funext i
      change pin F u x i = pin F u y i
      by_cases hi : i.val ∈ F
      · simp [pin,hi]
      · simpa [pin,hi] using e i (Finset.mem_sdiff.mpr ⟨i.property,hi⟩)
    · intro x y e
      funext i
      change act σ (pin F u x) i = act σ (pin F u y) i
      rw [pin_act h,pin_act h]
      by_cases hi : i.val ∈ F
      · simp [pin,hi]
      · simpa [pin,hi,act] using e (σ i)
          (Finset.mem_image_of_mem σ (Finset.mem_sdiff.mpr ⟨i.property,hi⟩))
  have eq := ind.map_prod_eq_prod_map_map (mf.comp (pin_m _)).aemeasurable
    (mg.comp ((act_meas _).comp (pin_m _))).aemeasurable
  rw [← Measure.map_map mf (pin_m _), ← Measure.map_map mg ((act_meas _).comp (pin_m _)),
    ← Measure.map_map (act_meas _) (pin_m _), show μ.map (pin F u) = given F u from rfl,
    given_act h] at eq
  rw [given, Measure.map_map (by fun_prop) (pin_m _)]
  exact eq

/-- The kernel above integrates to the original law with the actual finite head. -/
theorem split_law (F : Window) :
    ((headLaw F).prod μ).map (fun z => pin F z.1 z.2) = μ := by
  let b := pin F default
  have mb : Measurable b := pin_m _
  have mh := F.measurable_restrict (X := fun _ => C)
  have ind : IndepFun F.restrict b μ := by
    refine independent (s := (↑F : Set ℕ)) (t := (↑F : Set ℕ)ᶜ) disjoint_compl_right
      mh mb F.dependsOn_restrict ?_
    intro x y e
    funext i
    by_cases hi : i ∈ F
    · simp [b,pin,hi]
    · simpa [b,pin,hi] using e i hi
  have eq := ind.map_prod_eq_prod_map_map mh.aemeasurable mb.aemeasurable
  rw [head_law] at eq
  have pr : (headLaw F).prod (μ.map b) =
      ((headLaw F).prod μ).map (Prod.map id b) := by
    simpa using Measure.map_prod_map (headLaw F) μ measurable_id mb
  rw [pr] at eq
  let glue : Read F × Ω → Ω := fun z => pin F z.1 z.2
  have mg : Measurable glue := pin_meas measurable_fst measurable_snd
  have p := congrArg (Measure.map glue) eq
  rw [Measure.map_map mg (mh.prodMk mb),
    Measure.map_map mg (measurable_id.prodMap mb)] at p
  have l : glue ∘ (fun x : Ω => (F.restrict x,b x)) = id := by
    funext x i
    by_cases hi : i ∈ F <;> simp [glue,b,pin,hi,Finset.restrict]
  have r : glue ∘ Prod.map id b = glue := by
    funext z i
    by_cases hi : i ∈ F <;> simp [glue,b,pin,hi]
  rw [l,r,Measure.map_id] at p
  exact p.symm

def joining (σ : Perm) := μ.map (fun x => (x,act σ x))
def both (F : Window) (z : Read F × Ω × Ω) := (pin F z.1 z.2.1, pin F z.1 z.2.2)
def relative (F : Window) := ((headLaw F).prod (μ.prod μ)).map (both F)

lemma both_m (F : Window) : Measurable (both F) :=
  (pin_meas measurable_fst measurable_snd.fst).prodMk
    (pin_meas measurable_fst measurable_snd.snd)

lemma pair_m (σ : Perm) : Measurable (fun x => (x,act σ x)) :=
  measurable_id.prodMk (act_meas σ)

/-- Test the integrated join by *any* measurable set of the two finite reads. -/
theorem relative_window (h : Apart F S T σ) :
    (joining σ).map (Prod.map S.restrict T.restrict) =
    (relative F).map (Prod.map S.restrict T.restrict) := by
  let read := Prod.map (S.restrict (π := fun _ => C)) (T.restrict (π := fun _ => C))
  have m : Measurable read := S.measurable_restrict.prodMap T.measurable_restrict
  have mg : Measurable (fun z : Read F × Ω => pin F z.1 z.2) :=
    pin_meas measurable_fst measurable_snd
  change (joining σ).map read = (relative F).map read
  rw [joining, relative, Measure.map_map m (pair_m _), Measure.map_map m (both_m _)]
  conv_lhs => rw [← split_law F, Measure.map_map (m.comp (pair_m σ)) mg]
  ext A hA
  rw [Measure.map_apply ((m.comp (pair_m σ)).comp mg) hA,
    Measure.map_apply (m.comp (both_m _)) hA, Measure.prod_apply (((m.comp (pair_m σ)).comp mg) hA),
    Measure.prod_apply ((m.comp (both_m _)) hA)]
  apply lintegral_congr
  intro u
  have e := window_law h u
  rw [given, Measure.map_map (by fun_prop) (pin_m _),
    Measure.map_map S.measurable_restrict (pin_m _), Measure.map_map T.measurable_restrict (pin_m _),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)] at e
  have a := congrArg (fun ν : Measure (Read S × Read T) => ν A) e
  rw [Measure.map_apply (by fun_prop) hA, Measure.map_apply (by fun_prop) hA] at a
  exact a

theorem two_windows (inf : ∀ i, {j | part j = part i}.Infinite) (F S T : Window) :
    ∃ σ, Swaps part (S ∪ T ∪ F) ((S ∪ T) \ F) σ ∧ Apart F S T σ ∧
      (joining σ).map (Prod.map S.restrict T.restrict) =
      (relative F).map (Prod.map S.restrict T.restrict) := by
  obtain ⟨σ,h⟩ := make_swaps (D := (S ∪ T) \ F) (U := S ∪ T ∪ F) inf
    (Finset.sdiff_subset.trans Finset.subset_union_left)
  have a := h.apart Finset.subset_union_left Finset.subset_union_right
  exact ⟨σ,h,a,relative_window a⟩

def Marginals (ν : Measure (Ω × Ω)) := ν.map Prod.fst = μ ∧ ν.map Prod.snd = μ

lemma joining_marginals (σ : Perm) : Marginals (joining σ) := by
  unfold Marginals joining
  rw [Measure.map_map measurable_fst (pair_m _),Measure.map_map measurable_snd (pair_m _)]
  exact ⟨Measure.map_id,act_law σ⟩

lemma relative_marginals (F : Window) : Marginals (relative F) := by
  have aux {p : Ω × Ω → Ω} (m : Measurable p) (e : (μ.prod μ).map p = μ) :
      ((headLaw F).prod (μ.prod μ)).map (fun z => pin F z.1 (p z.2)) = μ := by
    have q := Measure.map_prod_map (headLaw F) (μ.prod μ) measurable_id m
    rw [Measure.map_id,e] at q
    have t := split_law F
    rw [q, Measure.map_map (pin_meas measurable_fst measurable_snd)
      (measurable_id.prodMap m)] at t
    exact t
  unfold Marginals relative
  rw [Measure.map_map measurable_fst (both_m _),Measure.map_map measurable_snd (both_m _)]
  exact ⟨aux measurable_fst (by simp),aux measurable_snd (by simp)⟩

theorem conditioned (F : Window) {A : Set Ω} {H : Set (Read F)}
    (ma : MeasurableSet A) (mh : MeasurableSet H) :
    μ (A ∩ F.restrict ⁻¹' H) = ∫⁻ u in H, given F u A ∂headLaw F := by
  have m := ma.inter (F.measurable_restrict mh)
  have g : Measurable (fun z : Read F × Ω => pin F z.1 z.2) :=
    pin_meas measurable_fst measurable_snd
  conv_lhs => rw [← split_law F, Measure.map_apply g m, Measure.prod_apply (g m)]
  rw [← lintegral_indicator mh]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ H <;>
    simp [Set.indicator,hu,given,Measure.map_apply (pin_m _) ma,
      Set.preimage,head_pin]

instance (σ : Perm) : IsProbabilityMeasure (joining σ) := by unfold joining; infer_instance
instance (F : Window) : IsProbabilityMeasure (relative F) := by unfold relative; infer_instance

theorem approx_window {A : Set Ω} (ma : MeasurableSet A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Window, ∃ B : Set (Read S), MeasurableSet B ∧ μ.real (cylinder S B ∆ A) < δ := by
  obtain ⟨t,ht,h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
    isSetRing_measurableCylinders ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
      (univ_mem_measurableCylinders (fun _ : ℕ => C)), by simp⟩
    generateFrom_measurableCylinders.symm ma (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨S,B,hB,rfl⟩ := (mem_measurableCylinders t).mp ht
  exact ⟨S,B,hB, (ENNReal.toReal_lt_of_lt_ofReal h)⟩

lemma rect_error {ν : Measure (Ω × Ω)} [IsFiniteMeasure ν] (m : Marginals ν)
    {A B A' B' : Set Ω} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ma' : MeasurableSet A') (mb' : MeasurableSet B') :
    |ν.real (A ×ˢ B) - ν.real (A' ×ˢ B')| ≤ μ.real (A' ∆ A) + μ.real (B' ∆ B) := by
  have err : ν.real (Prod.fst ⁻¹' (A' ∆ A) ∪ Prod.snd ⁻¹' (B' ∆ B)) ≤
      μ.real (A' ∆ A) + μ.real (B' ∆ B) := by
    apply (measureReal_union_le _ _).trans
    rw [measureReal_def,measureReal_def,← Measure.map_apply measurable_fst (ma'.symmDiff ma),
      ← Measure.map_apply measurable_snd (mb'.symmDiff mb),m.1,m.2]
    exact le_rfl
  rw [abs_sub_le_iff]
  constructor <;> apply (le_measureReal_sdiff _).trans <;> try finiteness
  all_goals
    apply le_trans _ err
    refine measureReal_mono ?_
    intro z hz
    simp only [Set.mem_sdiff,Set.mem_prod,mem_union,mem_preimage,Set.symmDiff_def] at hz ⊢
    tauto

def Moves (part : ℕ → κ) (F : Window) (g : ℕ → Perm) :=
  ∀ n, Swaps part (Finset.range n ∪ F) (Finset.range n \ F) (g n)

theorem growing (inf : ∀ i, {j | part j = part i}.Infinite) (F : Window) :
    ∃ g, Moves part F g :=
  Classical.axiomOfChoice fun n => make_swaps (D := Finset.range n \ F)
    (U := Finset.range n ∪ F) inf (Finset.sdiff_subset.trans Finset.subset_union_left)

variable {g : ℕ → Perm}

lemma Moves.eventual (h : Moves part F g) (S T : Window) :
    ∀ᶠ n in atTop, Apart F S T (g n) := by
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop S),
    tendsto_finset_range.eventually (eventually_ge_atTop T)] with n hs ht
  exact (h n).apart hs ht

theorem borel_rect (h : Moves part F g) {A B : Set Ω} (ma : MeasurableSet A)
    (mb : MeasurableSet B) : Tendsto (fun n => (joining (g n)).real (A ×ˢ B))
      atTop (𝓝 ((relative F).real (A ×ˢ B))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨S,L,ml,el⟩ := approx_window ma (show 0 < ε/4 by positivity)
  obtain ⟨T,R,mr,er⟩ := approx_window mb (show 0 < ε/4 by positivity)
  filter_upwards [h.eventual S T] with n hn
  have eq : (joining (g n)).real (cylinder S L ×ˢ cylinder T R) =
      (relative F).real (cylinder S L ×ˢ cylinder T R) := by
    have m := (S.measurable_restrict (X := fun _ => C)).prodMap
      (T.measurable_restrict (X := fun _ => C))
    have e := congrArg (fun ν : Measure (Read S × Read T) => ν (L ×ˢ R)) (relative_window hn)
    rw [Measure.map_apply m (ml.prod mr),Measure.map_apply m (ml.prod mr)] at e
    exact congrArg ENNReal.toReal e
  have a := rect_error (joining_marginals (g n)) ma mb (ml.cylinder S) (mr.cylinder T)
  have b := rect_error (relative_marginals F) ma mb (ml.cylinder S) (mr.cylinder T)
  rw [eq,abs_sub_le_iff] at a
  rw [abs_sub_le_iff] at b
  rw [Real.dist_eq,abs_sub_lt_iff]
  constructor <;> linarith

theorem observations {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (h : Moves part F g) {f : Ω → Y} {k : Ω → Z} (mf : Measurable f) (mk : Measurable k)
    {A : Set Y} {B : Set Z} (ma : MeasurableSet A) (mb : MeasurableSet B) :
    Tendsto (fun n => μ.real {x | f x ∈ A ∧ k (act (g n) x) ∈ B}) atTop
      (𝓝 ((relative F).real {z | f z.1 ∈ A ∧ k z.2 ∈ B})) := by
  have p := borel_rect h (mf ma) (mk mb)
  simp only [joining,measureReal_def,Measure.map_apply (pair_m _) ((mf ma).prod (mk mb))] at p
  exact p

def diag {Y : Type*} (f : Ω → Y) := {z : Ω × Ω | f z.1 = f z.2}

lemma finite_diag {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    (h : Moves part F g) {f : Ω → Y} (mf : Measurable f) :
    Tendsto (fun n => (joining (g n)).real (diag f)) atTop (𝓝 ((relative F).real (diag f))) := by
  let A := fun y => f ⁻¹' {y}
  have ma (y) : MeasurableSet (A y) := mf (measurableSet_singleton _)
  have e : diag f = ⋃ y, A y ×ˢ A y := by
    ext z
    simp [diag,A,eq_comm]
  have dis : Pairwise (Disjoint on fun y => A y ×ˢ A y) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun z hi hj =>
      ne ((show f z.1 = i from hi.1).symm.trans hj.1)
  have eq (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] :
      ν.real (diag f) = ∑ y, ν.real (A y ×ˢ A y) := by
    rw [e,measureReal_iUnion_fintype dis (fun y => (ma y).prod (ma y))]
  simp_rw [eq]
  exact tendsto_finsetSum _ fun y _ => borel_rect h (ma y) (ma y)

/-- The approximation gives the diagonal bound for Borel labels, including a missing symbol. -/
theorem collision {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    (h : Moves part F g) {f : Ω → Y} (mf : Measurable f) {p : ℝ}
    (hp : ∀ᶠ n in atTop, p ≤ μ.real {x | f x = f (act (g n) x)}) :
    p ≤ (relative F).real (diag f) := by
  obtain ⟨e,me,inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  let r (n : ℕ) (x : Ω) (i : Fin n) := e (f x) i
  have mr (n) : Measurable (r n) := .of_eval fun _ => (me.comp mf).eval
  have md (n) : MeasurableSet (diag (r n)) :=
    measurableSet_eq_fun ((mr n).comp measurable_fst) ((mr n).comp measurable_snd)
  have anti : Antitone (fun n => diag (r n)) := by
    intro n m le z hz
    exact funext fun i => congrFun (show r m z.1 = r m z.2 from hz) (Fin.castLE le i)
  have eq : diag f = ⋂ n, diag (r n) := by
    ext z
    rw [mem_iInter]
    constructor
    · intro hz n
      change f z.1 = f z.2 at hz
      exact funext fun i => congrFun (congrArg e hz) i
    · intro hz
      exact inj (funext fun i => congrFun (show r (i+1) z.1 = r (i+1) z.2 from hz _)
        ⟨i,Nat.lt_succ_self i⟩)
  rw [eq]
  have t := tendsto_measure_iInter_atTop (μ := relative F)
    (fun i => (md i).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  apply ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t)
  intro n
  apply ge_of_tendsto (finite_diag h (mr n))
  filter_upwards [hp] with k hk
  rw [joining,measureReal_def,Measure.map_apply (pair_m _) (md n)]
  exact hk.trans (measureReal_mono (fun x hx => funext fun i =>
    congrFun (congrArg e (show f x = f (act (g k) x) from hx)) i))

end InvariantsUniversality.RowPermutation
