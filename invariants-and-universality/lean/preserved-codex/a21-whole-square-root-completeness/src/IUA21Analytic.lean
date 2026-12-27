import Lean
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.Group.Basic
namespace IU.A21
abbrev TreeCode := List Nat → Prop
def IsTree (T : TreeCode) : Prop := ∀ ⦃x y : List Nat⦄, x <+: y → T y → T x
def branchPrefix (b : Nat → Nat) (n : Nat) : List Nat := List.ofFn (fun i : Fin n => b i)
theorem prefix_succ (b : Nat → Nat) (n : Nat) :
    branchPrefix b (n+1) = b 0 :: branchPrefix (fun j => b (j+1)) n := by
  unfold branchPrefix
  rw [List.ofFn_succ]
  rfl
def Branch (T : TreeCode) (b : Nat → Nat) : Prop := ∀ n, T (branchPrefix b n)
def pad (T : TreeCode) : TreeCode
  | [] => True
  | 0 :: s => T s
  | (k+1) :: s => s.length ≤ k ∧ ∀ z ∈ s, z = 0
theorem pad_isTree {T : TreeCode} (hT : IsTree T) : IsTree (pad T) := by
  intro x y h hY
  cases x with
  | nil => exact True.intro
  | cons a xs =>
    rcases h with ⟨zs, rfl⟩
    change pad T (a :: (xs ++ zs)) at hY
    cases a with
    | zero =>
      exact hT ⟨zs, rfl⟩ hY
    | succ k =>
      change (xs ++ zs).length ≤ k ∧ (∀ z ∈ xs ++ zs, z = 0) at hY
      change xs.length ≤ k ∧ (∀ z ∈ xs, z = 0)
      constructor
      · simp only [List.length_append] at hY
        omega
      · intro z hz
        exact hY.2 z (List.mem_append_left _ hz)
theorem pad_unbounded (T : TreeCode) (n : Nat) :
    ∃ s : List Nat, n ≤ s.length ∧ pad T s := by
  refine ⟨(n+1) :: List.replicate n 0, ?_, ?_⟩
  · simp
  · change (List.replicate n 0).length ≤ n ∧ _
    simp [List.mem_replicate]
theorem pad_illFounded_iff (T : TreeCode) :
    (∃ b, Branch (pad T) b) ↔ ∃ b, Branch T b := by
  constructor
  · rintro ⟨b, hb⟩
    have h0 : b 0 = 0 := by
      cases h : b 0 with
      | zero => rfl
      | succ k =>
        have H := hb (k+2)
        change pad T (branchPrefix b ((k+1)+1)) at H
        rw [prefix_succ, h] at H
        change (branchPrefix (fun j => b (j+1)) (k+1)).length ≤ k ∧ _ at H
        have hbad := H.1
        rw [show (branchPrefix (fun j => b (j+1)) (k+1)).length = k+1 by simp [branchPrefix]] at hbad
        omega
    refine ⟨fun j => b (j+1), fun n => ?_⟩
    have H := hb (n+1)
    rw [prefix_succ, h0] at H
    exact H
  · rintro ⟨b, hb⟩
    let c : Nat → Nat := fun n => match n with | 0 => 0 | j+1 => b j
    refine ⟨c, fun n => ?_⟩
    cases n with
    | zero => exact True.intro
    | succ n =>
      rw [prefix_succ]
      exact hb n
def padBool (T : List Nat → Bool) : List Nat → Bool
  | [] => true
  | 0 :: s => T s
  | (k+1) :: s => s.length ≤ k && s.all (· == 0)
theorem padBool_spec (T : List Nat → Bool) (s : List Nat) :
    padBool T s = true ↔ pad (fun t => T t = true) s := by
  cases s with
  | nil => simp [padBool, pad]
  | cons x xs =>
    cases x <;> simp [padBool, pad, List.all_eq_true]

#print axioms pad_isTree
#print axioms pad_unbounded
#print axioms pad_illFounded_iff
abbrev Baire := Nat → Nat
theorem branchPrefix_length (b : Baire) (n : Nat) : (branchPrefix b n).length = n := by
  simp [branchPrefix]
theorem take_branchPrefix (b : Baire) {m n : Nat} (h : m ≤ n) :
    (branchPrefix b n).take m = branchPrefix b m := by
  apply List.ext_getElem
  · simp [branchPrefix, h]
  · intro i h₁ h₂
    simp [branchPrefix, List.getElem_take, List.getElem_ofFn]
theorem eq_of_branchPrefix_eq {b c : Baire} {i n : Nat} (h : i < n)
    (H : branchPrefix b n = branchPrefix c n) : b i = c i := by
  have h₁ : i < (branchPrefix b n).length := by simpa [branchPrefix_length] using h
  have h₂ : i < (branchPrefix c n).length := by simpa [branchPrefix_length] using h
  have hEq := congrArg (fun l : List Nat => l[i]?) H
  rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] at hEq
  simpa [branchPrefix, List.getElem_ofFn] using hEq
def rawGraphTree (f : Baire → Baire) (y : Baire) (s : List Nat) : Prop :=
  ∃ x : Baire, branchPrefix x s.length = s ∧
    branchPrefix (f x) s.length = branchPrefix y s.length
theorem rawGraphTree_isTree (f : Baire → Baire) (y : Baire) :
    IsTree (rawGraphTree f y) := by
  intro s t hst ht
  have h := hst.length_le
  obtain ⟨x, hx, hy⟩ := ht
  refine ⟨x, ?_, ?_⟩
  · have hh := congrArg (List.take s.length) hx
    rw [take_branchPrefix x h] at hh
    rcases hst with ⟨rs, rfl⟩
    simpa [List.take_append_of_le_length] using hh
  · have hh := congrArg (List.take s.length) hy
    rwa [take_branchPrefix (f x) h, take_branchPrefix y h] at hh
theorem rawGraphTree_has_witness (f : Baire → Baire) (y x : Baire)
    (h : f x = y) : Branch (rawGraphTree f y) x := by
  intro n
  exact ⟨x, by simp [branchPrefix_length], by rw [h]⟩
noncomputable def rawGraphTreeBool (f : Baire → Baire) (y : Baire) (s : List Nat) : Bool :=
  @decide _ (Classical.propDecidable (rawGraphTree f y s))
theorem rawGraphTreeBool_spec (f : Baire → Baire) (y : Baire) (s : List Nat) :
    rawGraphTreeBool f y s = true ↔ rawGraphTree f y s := by
  simp [rawGraphTreeBool]

open Filter Set
open scoped Topology
theorem analytic_squares {G : Type*} [TopologicalSpace G] [PolishSpace G] [Mul G] [ContinuousMul G] :
    MeasureTheory.AnalyticSet (Set.range fun r : G => r * r) :=
  MeasureTheory.analyticSet_range_of_polishSpace (continuous_id.mul continuous_id)
theorem padBool_continuous : Continuous padBool := by
  apply continuous_pi
  intro s
  cases s with
  | nil => exact continuous_const
  | cons a t =>
    cases a with
    | zero => exact continuous_apply t
    | succ k => exact continuous_const
theorem prefixTendsto {x : Nat → Baire} {b : Baire}
    (h : ∀ n, branchPrefix (x n) n = branchPrefix b n) :
    Tendsto x atTop (𝓝 b) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  exact (eq_of_branchPrefix_eq hn (h n)).symm
theorem rawGraphTree_iff_range {f : Baire → Baire} (hf : Continuous f) (y : Baire) :
    (∃ b, Branch (rawGraphTree f y) b) ↔ y ∈ range f := by
  constructor
  · rintro ⟨b, hb⟩
    have H : ∀ n, ∃ x : Baire, branchPrefix x n = branchPrefix b n ∧
        branchPrefix (f x) n = branchPrefix y n := by
      intro n
      simpa [Branch, rawGraphTree, branchPrefix_length] using hb n
    choose x hx hfx using H
    refine ⟨b, ?_⟩
    exact tendsto_nhds_unique ((hf.tendsto b).comp (prefixTendsto hx))
      (prefixTendsto (x := fun n => f (x n)) hfx)
  · rintro ⟨x, hx⟩
    exact ⟨x, rawGraphTree_has_witness f y x hx⟩
theorem rawGraphTreeBool_continuous (f : Baire → Baire) : Continuous (rawGraphTreeBool f) := by
  apply continuous_pi
  intro s
  let g : (Fin s.length → Nat) → Bool := fun a =>
    @decide _ (Classical.propDecidable (∃ x : Baire, branchPrefix x s.length = s ∧
      branchPrefix (f x) s.length = List.ofFn a))
  change Continuous (fun y : Baire => g (fun i => y i))
  exact (continuous_of_discreteTopology (f := g)).comp
    (continuous_pi (fun i : Fin s.length => continuous_apply (i : Nat)))
theorem paddedIF_hard (A : Set Baire) (hA : MeasureTheory.AnalyticSet A) :
    ∃ F : Baire → List Nat → Bool, Continuous F ∧
      (∀ y, IsTree (fun s => F y s = true)) ∧
      (∀ y n, ∃ s : List Nat, n ≤ s.length ∧ F y s = true) ∧
      (∀ y, (∃ b, Branch (fun s => F y s = true) b) ↔ y ∈ A) := by
  rw [MeasureTheory.AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · refine ⟨fun _ => padBool (fun _ => false), continuous_const, ?_, ?_, ?_⟩
    · intro y s t hst ht
      exact (padBool_spec _ _).2 (pad_isTree (fun {_ _} _ h => by cases h) hst ((padBool_spec _ _).1 ht))
    · intro y n
      obtain ⟨s, hs, ht⟩ := pad_unbounded (fun _ => false = true) n
      exact ⟨s, hs, (padBool_spec _ _).2 ht⟩
    · intro y
      have H : (fun s => padBool (fun _ => false) s = true) = pad (fun _ => false = true) :=
        funext (fun s => propext (padBool_spec _ s))
      rw [H, pad_illFounded_iff]
      constructor
      · rintro ⟨b, hb⟩
        have bad : false = true := hb 0
        cases bad
      · simp
  · have H (y : Baire) : (fun s => (padBool ∘ rawGraphTreeBool f) y s = true) =
        pad (rawGraphTree f y) := by
      funext s
      simp only [Function.comp_apply]
      rw [propext (padBool_spec _ s)]
      have hd : (fun t => rawGraphTreeBool f y t = true) = rawGraphTree f y :=
        funext (fun t => propext (rawGraphTreeBool_spec f y t))
      rw [hd]
    refine ⟨padBool ∘ rawGraphTreeBool f,
      padBool_continuous.comp (rawGraphTreeBool_continuous f), ?_, ?_, ?_⟩
    · intro y
      rw [H]
      exact pad_isTree (rawGraphTree_isTree f y)
    · intro y n
      obtain ⟨s, hs, ht⟩ := pad_unbounded (rawGraphTree f y) n
      exact ⟨s, hs, Eq.mpr (congrFun (H y) s) ht⟩
    · intro y
      rw [H, pad_illFounded_iff, rawGraphTree_iff_range hf]
#print axioms analytic_squares
#print axioms paddedIF_hard

end IU.A21
