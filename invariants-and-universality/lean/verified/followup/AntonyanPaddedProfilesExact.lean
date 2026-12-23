module
public import AntonyanProductWeightExact

@[expose] public section
open Set Function Filter TopologicalSpace Cardinal
open scoped Topology Classical Cardinal
universe u v w
namespace IU.FixedGroupHosts
noncomputable section

structure CompactActionHost where
  carrier : Type u
  topology : TopologicalSpace carrier
  compact : @CompactSpace carrier topology
  separated : @T2Space carrier topology
  action : @FixedAction carrier topology

def CompactActionHost.weightAtMost (A : CompactActionHost.{u}) (κ : Cardinal.{u}) : Prop :=
  @WeightAtMost A.carrier A.topology κ

def CompactActionHost.weightExactly (A : CompactActionHost.{u}) (κ : Cardinal.{u}) : Prop :=
  @WeightExactly A.carrier A.topology κ

def CompactActionHost.metrizable (A : CompactActionHost.{u}) : Prop :=
  @MetrizableSpace A.carrier A.topology

def CompactActionHost.receives (Y : CompactActionHost.{u}) {X : Type v} [TopologicalSpace X]
    (G : FixedAction X) : Prop := @EquivariantInclusion X Y.carrier _ Y.topology G Y.action

abbrev padFactorType {S P : Type u} (m : S → Modulus) : S ⊕ P → Type :=
  fun t => match t with
    | .inl s => TailProfile (m s)
    | .inr _ => Bool

instance padFactorTopology {S P : Type u} (m : S → Modulus) (s : S ⊕ P) :
    TopologicalSpace (padFactorType m s) :=
  match s with
  | .inl t => inferInstanceAs (TopologicalSpace (TailProfile (m t)))
  | .inr _ => inferInstanceAs (TopologicalSpace Bool)

instance padFactorSecondCountable {S P : Type u} (m : S → Modulus) (s : S ⊕ P) :
    SecondCountableTopology (padFactorType m s) := by
  cases s with
  | inl t =>
    change SecondCountableTopology (TailProfile (m t))
    let _ : MetricSpace (TailProfile (m t)) := TopologicalSpace.metrizableSpaceMetric _
    infer_instance
  | inr _ => exact inferInstanceAs (SecondCountableTopology Bool)

instance padFactorNonempty {S P : Type u} (m : S → Modulus) (s : S ⊕ P) :
    Nonempty (padFactorType m s) := by
  cases s with
  | inl t => exact ⟨profileZero (m t)⟩
  | inr _ => exact ⟨false⟩

instance padFactorCompact {S P : Type u} (m : S → Modulus) (s : S ⊕ P) :
    CompactSpace (padFactorType m s) := by cases s <;> exact inferInstance

instance padFactorSeparated {S P : Type u} (m : S → Modulus) (s : S ⊕ P) :
    T2Space (padFactorType m s) := by cases s <;> exact inferInstance

def padFactorAction {S P : Type u} (m : S → Modulus) (s : S ⊕ P) :
    FixedAction (padFactorType m s) := by
  cases s with
  | inl t => exact profileAction (m t)
  | inr _ => exact idleFixedAction Bool

def padHost {S P : Type u} (m : S → Modulus) : CompactActionHost.{u} :=
  ⟨∀ t : S ⊕ P, padFactorType m t,inferInstance,inferInstance,inferInstance,
    productFixedAction (padFactorAction m)⟩

theorem padHost_metric {S P : Type} [Countable S] [Countable P] (m : S → Modulus) :
    (padHost (P := P) m).metrizable := by
  change MetrizableSpace (∀ i : S ⊕ P, padFactorType m i)
  infer_instance

theorem padHost_weightAtMost {S P : Type u} (m : S → Modulus)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hS : Cardinal.mk S ≤ κ) (hP : Cardinal.mk P ≤ κ) :
    (padHost (P := P) m).weightAtMost κ := by
  apply countable_factor_product_weight hκ
  rw [Cardinal.mk_sum]
  simp only [Cardinal.lift_id]
  exact (add_le_add hS hP).trans_eq (Cardinal.add_eq_self hκ)

theorem padHost_weightExactly {S P : Type u} (m : S → Modulus)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hS : Cardinal.mk S ≤ κ) (hP : Cardinal.mk P = κ) :
    (padHost (P := P) m).weightExactly κ := by
  refine ⟨padHost_weightAtMost m hκ hS hP.le,?_⟩
  intro ν hν hH
  let spike (i : P) (t : S ⊕ P) : padFactorType m t :=
    match t with
    | .inl s => profileZero (m s)
    | .inr j => decide (j=i)
  let openSpike (i : P) : Set (∀ t : S ⊕ P, padFactorType m t) :=
    {z | z (.inr i) = true}
  change WeightAtMost (∀ t : S ⊕ P, padFactorType m t) ν at hH
  have ho (i : P) : IsOpen (openSpike i) := by
    change IsOpen ((fun z : (∀ t : S ⊕ P, padFactorType m t) => z (.inr i)) ⁻¹' {true})
    exact (isOpen_discrete {true}).preimage (continuous_apply (Sum.inr i))
  have w : Cardinal.mk P ≤ ν := weight_lower_of_discrete_spikes hH spike openSpike ho
    (fun i => by change decide (i=i) = true; simp)
    (fun i j h => by change decide (i=j) = true at h; exact (of_decide_eq_true h).symm)
  exact hν.not_ge (hP ▸ w)


theorem allocate_profiles {S P : Type u} (m : S → Modulus)
    {X : Type v} {Y : Type w} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]
    (A : FixedAction X) (C : FixedAction Y) (J : X → Y) (hJ : Continuous J)
    (heq : ∀ g x, J (A.act g x) = C.act g (J x))
    {I : Type u} (f : I → C(Y,unitInterval)) (hF : ScalarGenerates (fun i x => f i (J x)))
    (s : I ↪ S)
    (hF' : ∀ i n g, tailGroup (m (s i) n) g → ∀ y,
      dist (f i (C.act g y)) (f i y) ≤ profileScale n) :
    (padHost (P := P) m).receives A := by
  let Q := ∀ t : S ⊕ P, padFactorType m t
  have hSlot (r : S) (h : ∃ i, s i = r) : ∀ n g, tailGroup (m r n) g → ∀ y,
      dist (f h.choose (C.act g y)) (f h.choose y) ≤ profileScale n := by
    intro n g hg
    apply hF' h.choose n g
    simpa only [h.choose_spec] using hg
  let val (x : X) (r : S) : TailProfile (m r) :=
    if h : ∃ i, s i = r then scalarProfile C (f h.choose) (m r) (hSlot r h) (J x)
    else profileZero (m r)
  let F (x : X) (t : S ⊕ P) : padFactorType m t :=
    match t with
    | .inr _ => false
    | .inl r => val x r
  let q (i : I) : C(Q,unitInterval) := ⟨fun p => (p (.inl (s i))).val 0,
    (continuous_apply (0 : FlipGroup)).comp (continuous_subtype_val.comp (continuous_apply _))⟩
  have hFe (i : I) (x : X) : q i (F x) = f i (J x) := by
    have h : ∃ j, s j = s i := ⟨i,rfl⟩
    change (val x (s i)).val 0 = _
    rw [show val x (s i) = scalarProfile C (f h.choose) (m (s i)) (hSlot _ h) (J x)
      from dite_eq_left h,scalarProfile_zero_evaluation]
    rw [s.injective h.choose_spec]
  have hFc : Continuous F := by
    apply continuous_pi
    intro t
    cases t with
    | inr _ => exact continuous_const
    | inl r =>
      change Continuous (fun x => val x r)
      by_cases h : ∃ i, s i = r
      · simpa only [val,dite_eq_left h,Function.comp_def] using (scalarProfile_continuous C (f h.choose) (m r) (hSlot r h)).comp hJ
      · simpa only [val,dite_eq_right h] using (continuous_const : Continuous (fun _ : X => profileZero (m r)))
  have hEmbed := embedding_from_scalar_pullbacks F q hFc
    (show ScalarGenerates (fun i x => q i (F x)) from by simpa only [hFe] using hF)
  refine ⟨F,hEmbed,?_⟩
  intro g x
  funext t
  cases t with
  | inr _ => rfl
  | inl r =>
    change val (A.act g x) r = (profileAction (m r)).act g (val x r)
    by_cases h : ∃ i, s i = r
    · simp only [val,dite_eq_left h,heq]
      exact scalarProfile_equivariant C _ _ _ g (J x)
    · simp only [val,dite_eq_right h,profileZero_fixed]

#print axioms allocate_profiles

end
end IU.FixedGroupHosts
