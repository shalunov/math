import IUPrinted15121ActualResidualFiniteFiberBooleanCofinality
import IUPrinted15121ActualBooleanPowerFunctorialEmbeddingAndFiniteHostLift

open Set
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector.ActualAtomlessEnlargement

universe u
noncomputable section

/-- The exact Stone product used in the printed atomless
enlargement. Each old clopen in B is an actual horizontal cylinder. -/
def pointSeed (B : Type u) [BooleanAlgebra B] :
    B ⊕ ULift.{u} ℕ → Set (StonePoint B × (ℕ → Bool))
  | .inl b => {x | x.1.mem b}
  | .inr n => {x | x.2 n.down = true}

abbrev Base (B : Type u) [BooleanAlgebra B] :=
  BooleanSubalgebra.closure (Set.range (pointSeed B))

def coord {B : Type u} [BooleanAlgebra B] (i : B ⊕ ULift.{u} ℕ) : Base B :=
  ⟨pointSeed B i,BooleanSubalgebra.mem_closure_of_mem ⟨i,rfl⟩⟩

def originalBooleanEmbedding {B : Type u} [BooleanAlgebra B] : BoundedLatticeHom B (Base B) where
  toFun b := coord (.inl b)
  map_bot' := Subtype.ext (Set.ext (fun x => Iff.intro x.1.bot_notMem False.elim))
  map_top' := Subtype.ext (Set.ext (fun x => Iff.intro (fun _ => trivial) (fun _ => x.1.top_mem)))
  map_inf' a b := Subtype.ext (Set.ext (fun x => x.1.inf_mem a b))
  map_sup' a b := Subtype.ext (Set.ext (fun x => x.1.sup_mem a b))

theorem originalBooleanEmbedding_injective {B : Type u} [BooleanAlgebra B] :
    Function.Injective (originalBooleanEmbedding (B := B)) := by
  intro b c h
  have he := congrArg (fun a : Base B => (a : Set (StonePoint B × (ℕ → Bool)))) h
  have hbc : StonePoint.basic b ⊆ StonePoint.basic c := by
    intro p hp
    have hx : (p,fun _ => false) ∈ (coord (.inl b) : Set (StonePoint B × (ℕ → Bool))) := hp
    exact (Set.ext_iff.mp he (p,fun _ => false)).mp hx
  have hcb : StonePoint.basic c ⊆ StonePoint.basic b := by
    intro p hp
    have hx : (p,fun _ => false) ∈ (coord (.inl c) : Set (StonePoint B × (ℕ → Bool))) := hp
    exact (Set.ext_iff.mp he (p,fun _ => false)).mpr hx
  exact le_antisymm (StonePoint.basic_subset_iff.1 hbc) (StonePoint.basic_subset_iff.1 hcb)

theorem bound {B : Type u} [BooleanAlgebra B] (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ)
    (hB : #B ≤ κ) : #(Base B : Type u) ≤ κ := by
  apply ResidualFiber.closure_card_le_of_le (pointSeed B) κ hκ
  simp only [Cardinal.mk_sum,Cardinal.lift_id]
  have hn : #(ULift.{u} ℕ) ≤ κ := by
    simpa only [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0] using hκ
  exact Cardinal.add_le_of_le hκ hB hn

private def PrefixDependent {B : Type u} [BooleanAlgebra B] (b : Set (StonePoint B × (ℕ → Bool))) (n : ℕ) : Prop :=
  ∀ i x y, (∀ k < n, x k = y k) → ((i,x) ∈ b ↔ (i,y) ∈ b)

private theorem finite_prefix {B : Type u} [BooleanAlgebra B] {b : Set (StonePoint B × (ℕ → Bool))}
    (hb : b ∈ Base B) : ∃ n, PrefixDependent b n := by
  refine BooleanSubalgebra.closure_bot_sup_induction
    (p := fun d _ => ∃ n, PrefixDependent d n) ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact ⟨0,fun _ _ _ _ => Iff.rfl⟩
    | inr n =>
      refine ⟨n.down + 1,fun i x y h => ?_⟩
      change x n.down = true ↔ y n.down = true
      exact Iff.of_eq (congrArg (fun k : Bool => k = true) (h n.down (Nat.lt_succ_self _)))
  · exact ⟨0,fun _ _ _ _ => Iff.rfl⟩
  · rintro b _ c _ ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨max n m,fun i x y h => ?_⟩
    exact or_congr (hn i x y (fun k hk => h k (hk.trans_le (le_max_left _ _))))
      (hm i x y (fun k hk => h k (hk.trans_le (le_max_right _ _))))
  · rintro b _ ⟨n,hn⟩
    exact ⟨n,fun i x y h => not_congr (hn i x y h)⟩

theorem nontrivial_base {B : Type u} [BooleanAlgebra B] (hI : Nonempty (StonePoint B)) : Nontrivial (Base B) := by
  obtain ⟨i⟩ := hI
  refine ⟨⟨⊥,⊤,fun e => ?_⟩⟩
  have ee := congrArg (fun b : Base B => (b : Set (StonePoint B × (ℕ → Bool)))) e
  have hi : (i,fun _ => false) ∈ ((⊤ : Base B) : Set (StonePoint B × (ℕ → Bool))) := trivial
  rw [← ee] at hi
  exact (show False from hi)

/-- A fresh coordinate properly splits every nonzero element of the
actual generated algebra, even over singular sizes. -/
theorem atomless_base {B : Type u} [BooleanAlgebra B] {b : Base B} (hb : b ≠ ⊥) :
    ∃ c : Base B, c ≠ ⊥ ∧ c < b := by
  classical
  let D := StonePoint B × (ℕ → Bool)
  have hn : ((b : Set D)).Nonempty := by
    apply Set.nonempty_iff_ne_empty.2
    intro e
    exact hb (Subtype.ext e)
  obtain ⟨⟨i,x⟩,hx⟩ := hn
  obtain ⟨n,hd⟩ := finite_prefix b.property
  let yes := Function.update x n true
  let no := Function.update x n false
  have hy : (i,yes) ∈ (b : Set D) := (hd i x yes
    (fun j hj => (Function.update_of_ne hj.ne _ _).symm)).1 hx
  have hr : (i,no) ∈ (b : Set D) := (hd i x no
    (fun j hj => (Function.update_of_ne hj.ne _ _).symm)).1 hx
  let c : Base B := b ⊓ coord (.inr ⟨n⟩)
  refine ⟨c,?_,lt_of_le_of_ne inf_le_left ?_⟩
  · intro e
    have hc : (i,yes) ∈ (c : Set D) := ⟨hy,Function.update_self _ _ _⟩
    rw [e] at hc
    exact hc
  · intro e
    have hc : (i,no) ∈ (c : Set D) := (congrArg (fun z : Base B => (z : Set D)) e).symm ▸ hr
    have hh : no n = true := hc.2
    exact Bool.noConfusion ((Function.update_self n false x).symm.trans hh)


/-- The original enlargement at each of the two separate cardinal
bounds. No hypothesis of a predefined atomless host is used. -/
theorem actual_atomless_enlargement_at_bound {B : Type u} [BooleanAlgebra B] [Nontrivial B]
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hB : #B ≤ κ) :
    ∃ C : Type u, ∃ inst : BooleanAlgebra C,
      let _ : BooleanAlgebra C := inst
      #C ≤ κ ∧ Nontrivial C ∧
      (∀ b : C, b ≠ ⊥ → ∃ c : C, c ≠ ⊥ ∧ c < b) ∧
      ∃ j : BoundedLatticeHom B C, Function.Injective j := by
  obtain ⟨p,_⟩ := StonePoint.point_of_nonzero (show (⊤ : B) ≠ ⊥ from top_ne_bot)
  exact ⟨Base B,inferInstance,bound κ hκ hB,nontrivial_base ⟨p⟩,
    fun _ hb => atomless_base hb,originalBooleanEmbedding,originalBooleanEmbedding_injective⟩

end
end InvariantsUniversality.ResidualDetector.ActualAtomlessEnlargement

#print axioms InvariantsUniversality.ResidualDetector.ActualAtomlessEnlargement.actual_atomless_enlargement_at_bound
