import RCBase
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1

theorem val_code (V : ℕ → TapeName) (c : EnumerationTest) :
    val V {t | c.eval t} = enumerationBooleanValue V c := by
  rw [val,dite_eq_left c.eval_borel]
  apply enumerationBoolean_ext
  intro t
  exact iff_of_eq (congrArg (fun A : Set ValueList => t ∈ A)
    (EnumerationTest.exists_code_of_borel c.eval_borel).choose_spec.symm)

theorem val_bit (V : ℕ → TapeName) (i k : ℕ) :
    val V {t | t i k = true} = V i k := val_code V (.atom i k true)

theorem val_compl (V : ℕ → TapeName) {A : Set ValueList} (h : MeasurableSet A) :
    val V Aᶜ = (val V A)ᶜ := by
  obtain ⟨c,rfl⟩ := EnumerationTest.exists_code_of_borel h
  rw [val_code]
  exact val_code V (.neg c)

theorem val_iInter (V : ℕ → TapeName) {A : ℕ → Set ValueList} (h : ∀ i, MeasurableSet (A i)) :
    val V (⋂ i, A i) = ⨅ i, val V (A i) := by
  choose c hc using fun n => EnumerationTest.exists_code_of_borel (h n)
  rw [show (⋂ i, A i) = {t | (EnumerationTest.conjunction c).eval t} by
    ext; simp only [mem_iInter,hc,mem_ofPred_eq,EnumerationTest.eval],val_code]
  exact iInf_congr (fun i => by rw [hc,val_code])

theorem val_inter (V : ℕ → TapeName) {A B : Set ValueList}
    (h : MeasurableSet A) (g : MeasurableSet B) :
    val V (A ∩ B) = val V A ⊓ val V B := by
  have e : A ∩ B = ⋂ i, duo A B i := by
    ext t
    rw [mem_iInter]
    refine ⟨fun ht i => ?_,fun ht => ⟨ht 0,ht 1⟩⟩
    unfold duo
    split
    · exact ht.1
    · exact ht.2
  rw [e,val_iInter V (A := duo A B) (by intro i; unfold duo; split <;> assumption)]
  refine le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1)) (le_iInf fun i => ?_)
  unfold duo
  split
  · exact inf_le_left
  · exact inf_le_right

theorem val_mono (V : ℕ → TapeName) {A B : Set ValueList}
    (h : MeasurableSet A) (g : MeasurableSet B) (sub : A ⊆ B) :
    val V A ≤ val V B := by
  have d := val_inter V h g
  rw [inter_eq_left.mpr sub] at d
  exact inf_eq_left.mp d.symm

@[simp] theorem val_empty (V : ℕ → TapeName) : val V ∅ = ⊥ := by
  have h := (bit_meas 0).preimage (measurable_pi_apply 0 :
    Measurable (fun t : ValueList => t 0))
  have a := val_inter V h h.compl
  rwa [inter_compl_self,val_compl V h,inf_compl_eq_bot] at a

@[simp] theorem val_univ (V : ℕ → TapeName) : val V univ = ⊤ := by
  simpa using val_compl V MeasurableSet.empty

@[simp] theorem ev_bit (z : TapeName) (k : ℕ) : ev z (bit k) = z k :=
  val_bit (fun _ => z) 0 k

theorem ev_compl (z : TapeName) {A : Set Cantor} (h : MeasurableSet A) :
    ev z Aᶜ = (ev z A)ᶜ :=
  val_compl _ (h.preimage (measurable_pi_apply 0))

theorem ev_inter (z : TapeName) {A B : Set Cantor} (h : MeasurableSet A) (g : MeasurableSet B) :
    ev z (A ∩ B) = ev z A ⊓ ev z B :=
  val_inter _ (h.preimage (measurable_pi_apply 0)) (g.preimage (measurable_pi_apply 0))

theorem ev_mono (z : TapeName) {A B : Set Cantor} (h : MeasurableSet A)
    (g : MeasurableSet B) (sub : A ⊆ B) : ev z A ≤ ev z B := by
  have d := ev_inter z h g
  rw [inter_eq_left.mpr sub] at d
  exact inf_eq_left.mp d.symm

@[simp] theorem ev_empty (z : TapeName) : ev z ∅ = ⊥ := val_empty _
@[simp] theorem ev_univ (z : TapeName) : ev z univ = ⊤ := val_univ _

theorem ev_iInter (z : TapeName) {A : ℕ → Set Cantor} (h : ∀ i, MeasurableSet (A i)) :
    ev z (⋂ i, A i) = ⨅ i, ev z (A i) := by
  unfold ev
  rw [preimage_iInter]
  exact val_iInter _ (fun i => (h i).preimage (measurable_pi_apply 0))

theorem ev_iUnion (z : TapeName) {A : ℕ → Set Cantor} (h : ∀ i, MeasurableSet (A i)) :
    ev z (⋃ i, A i) = ⨆ i, ev z (A i) := by
  apply compl_injective
  rw [← ev_compl _ (.iUnion h),compl_iUnion,ev_iInter _ (fun i => (h i).compl),compl_iSup]
  exact iInf_congr fun i => ev_compl _ (h i)

theorem ev_sdiff (z : TapeName) {A B : Set Cantor} (h : MeasurableSet A) (g : MeasurableSet B) :
    ev z (A \ B) = ⊥ ↔ ev z A ≤ ev z B := by
  rw [sdiff_eq,ev_inter z h g.compl,ev_compl z g,← disjoint_iff,disjoint_compl_right_iff]

theorem random_iff (ρ : Measure Cantor) (z : TapeName) :
    randomBoolean ρ z = ⊤ ↔ ∀ A, MeasurableSet A → ρ A = 0 → ev z A = ⊥ := by
  rw [randomBoolean,iInf_eq_top]
  exact ⟨fun h A hm hn => compl_eq_top.mp (h ⟨A,hm,hn⟩),
    fun h A => compl_eq_top.mpr (h _ A.2.1 A.2.2)⟩

theorem borel_induction {P : Set Cantor → Prop}
    (hbit : ∀ k, P (bit k))
    (hc : ∀ A, MeasurableSet A → P A → P Aᶜ)
    (hi : ∀ A : ℕ → Set Cantor, (∀ i, MeasurableSet (A i)) → (∀ i, P (A i)) → P (⋂ i, A i))
    {A : Set Cantor} (h : MeasurableSet A) : P A := by
  obtain ⟨c,he⟩ := EnumerationTest.exists_code_of_borel
    (h.preimage (measurable_pi_apply 0 : Measurable (fun t : ValueList => t 0)))
  have m : Measurable (fun r : Cantor => fun _ : ℕ => r) := measurable_pi_iff.mpr fun _ => measurable_id
  have H (e : EnumerationTest) : MeasurableSet {r : Cantor | e.eval (fun _ => r)} :=
    e.eval_borel.preimage m
  rw [show A = {r | c.eval (fun _ => r)} from
    congrArg (fun D => (fun r : Cantor => fun _ : ℕ => r) ⁻¹' D) he]
  clear he
  induction c with
  | atom i k b =>
    cases b
    · rw [show {r : Cantor | (EnumerationTest.atom i k false).eval (fun _ => r)} =
          (bit k)ᶜ by ext; simp [EnumerationTest.eval,bit]]
      exact hc _ (bit_meas k) (hbit k)
    · exact hbit k
  | neg c ih => exact hc _ (H c) ih
  | conjunction cs ih =>
    rw [show {r : Cantor | (EnumerationTest.conjunction cs).eval (fun _ => r)} =
        ⋂ i, {r | (cs i).eval (fun _ => r)} by ext; simp [EnumerationTest.eval]]
    exact hi _ (fun i => H _) ih
end InvariantsUniversality.RandomCollapse10B1
