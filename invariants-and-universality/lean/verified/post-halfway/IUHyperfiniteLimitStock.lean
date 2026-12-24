import IUHyperfiniteAdvanceStock

namespace InvariantsUniversality.HyperfiniteFlips
open Set Filter Function MeasureTheory
open scoped ENNReal Topology HyperfiniteFlips
open JPCube (Cantor fairHaar)

universe u
variable {X : Type u} [MeasurableSpace X]

theorem stage_chain [StandardBorelSpace X] {F : ℕ → Setoid X} (hF : Monotone F)
    (hmF : ∀ n, MeasurableSet {p : X × X | F n p.1 p.2})
    (hd : ∀ n, DJK.PresentedRows (F n)) (h0 : ∀ x y, F 0 x y → x = y)
    {K : Set (X × Cantor)} (hK : MeasurableSet K)
    (hKpos : ∀ x, 0 < fairHaar (Prod.mk x ⁻¹' K)) :
    ∃ a : ∀ n, Stage (F n) K, ∀ n, StageStep K (a n) (a (n+1)) := by
  classical
  let base : Stage (F 0) K :=
    ⟨fun _ => [],measurable_const,fun _ => rfl,fun x => by
      apply (hKpos x).trans_le
      apply measure_mono
      intro z hz y hy
      have e := (h0 x y hy).symm
      subst y
      have he : Word.fill [] z = z := by
        funext i
        simp [Word.fill,Chapter4.Eggleston.fillCantorPrefix]
      change (x,Word.fill [] z) ∈ K
      rw [he]
      exact hz⟩
  have next (n : ℕ) (s : Stage (F n) K) :=
    s.advance (hd (n+1)) (hd n) (hF (Nat.le_succ n)) (hmF n) hK
  let a : ∀ n, Stage (F n) K := Nat.rec (motive := fun n => Stage (F n) K)
    base (fun n s => Classical.choose (next n s))
  exact ⟨a,fun n => Classical.choose_spec (next n (a n))⟩

section
variable {F : ℕ → Setoid X} {K : Set (X × Cantor)}
variable (a : ∀ n, Stage (F n) K) (ha : ∀ n, StageStep K (a n) (a (n+1)))

include ha in
theorem stage_length_ge (x : X) (n : ℕ) : n ≤ ((a n).word x).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih ((ha n).grows x))

include ha in
theorem stage_prefix (x : X) {n m : ℕ} (hnm : n ≤ m) :
    ∃ q, (a m).word x = (a n).word x ++ q := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨[],(List.append_nil _).symm⟩
  | succ j hj ih =>
      obtain ⟨q,hq⟩ := ih
      obtain ⟨r,hr⟩ := (ha j).appended x
      exact ⟨q ++ r,by rw [hr,hq,List.append_assoc]⟩

def output (a : ∀ n, Stage (F n) K) (x : X) : Cantor :=
  fun i => ((a (i+1)).word x).read i

theorem output_measurable : Measurable (output a) := by
  exact measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun w : Word => w.read i)).comp (a (i+1)).measurable_word

include ha in
theorem output_matches_prefix (x : X) (n i : ℕ) (hi : i < ((a n).word x).length) :
    output a x i = ((a n).word x).read i := by
  unfold output
  by_cases h : i + 1 ≤ n
  · obtain ⟨q,hq⟩ := stage_prefix a ha x h
    have hlt : i < ((a (i+1)).word x).length :=
      (Nat.lt_succ_self i).trans_le (stage_length_ge a ha x (i+1))
    rw [hq,Word.read_append_left _ _ hlt]
  · obtain ⟨q,hq⟩ := stage_prefix a ha x (Nat.le_of_lt (Nat.lt_of_not_ge h))
    rw [hq,Word.read_append_left _ _ hi]

include ha in
theorem output_in_closed_section (hKc : ∀ x, IsClosed (Prod.mk x ⁻¹' K)) (x : X) :
    (x,output a x) ∈ K := by
  by_contra hn
  have hp : output a x ∈ (Prod.mk x ⁻¹' K)ᶜ := hn
  obtain ⟨n,_,hc⟩ := JPCube.exists_prefix (hKc x).isOpen_compl hp 0
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero ((a n).residual_pos x).ne'
  have hy : (x,((a n).word x).fill z) ∈ K := hz x ((F n).refl x)
  have hw : ((a n).word x).fill z ∈ PiNat.cylinder (output a x) n := by
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    have hj := hi.trans_le (stage_length_ge a ha x n)
    simp only [Word.fill, Chapter4.Eggleston.fillCantorPrefix,ite_eq_left hj,
      output_matches_prefix a ha x n i hj]
  exact hc hw hy

include ha in
theorem output_eventually_equal (hF : Monotone F) {x y : X} {n : ℕ} (hxy : F n x y) :
    ∃ N, ∀ i ≥ N, output a x i = output a y i := by
  let N := ((a n).word x).length
  have hWhen (m : ℕ) (hm : n ≤ m) :
      ∀ i, N ≤ i → i < ((a m).word x).length →
        ((a m).word x).read i = ((a m).word y).read i := by
    induction m,hm using Nat.le_induction with
    | base =>
      intro i hi hlt
      exact False.elim ((not_lt_of_ge hi) hlt)
    | succ m hm ih =>
      intro i hi hlt
      have hmxy := hF hm hxy
      have hLen : ((a m).word x).length = ((a m).word y).length :=
        (a m).length_same hmxy
      obtain ⟨q,hqx,hqy⟩ := (ha m).same_suffix hmxy
      rw [hqx,hqy]
      by_cases hc : i < ((a m).word x).length
      · rw [Word.read_append_left _ _ hc, Word.read_append_left _ _ (hLen ▸ hc)]
        exact ih i hi hc
      · rw [Word.read_append_right _ _ (le_of_not_gt hc),
            Word.read_append_right _ _ (hLen ▸ le_of_not_gt hc),hLen]
  refine ⟨N,fun i hi => ?_⟩
  have hn : n ≤ i + 1 := ((stage_length_ge a ha x n).trans hi).trans (Nat.le_succ i)
  exact hWhen (i+1) hn i hi ((Nat.lt_succ_self i).trans_le (stage_length_ge a ha x (i+1)))

end

theorem finite_flip_selector_of_closed_sections [StandardBorelSpace X] {E : Setoid X} (hE : DJK.Hyperfinite E)
    {K : Set (X × Cantor)} (hK : MeasurableSet K) (hKc : ∀ x, IsClosed (Prod.mk x ⁻¹' K))
    (hKpos : ∀ x, 0 < fairHaar (Prod.mk x ⁻¹' K)) :
    ∃ f : X → Cantor, Measurable f ∧ (∀ x, (x,f x) ∈ K) ∧
      (∀ x y, E x y → TauCeti.eZero (f x) (f y)) := by
  classical
  obtain ⟨G,hG,hGB,hGFin,hExh⟩ := hE
  let F := DJK.fromEquality G
  have hF : Monotone F := monotone_nat_of_le_succ (fun n => by
    cases n with
    | zero =>
      refine Setoid.le_def.mpr fun {x y} he => ?_
      change x = y at he
      subst y
      exact (G 0).refl x
    | succ n => exact hG (Nat.le_succ n))
  have hB (n : ℕ) : MeasurableSet {p : X × X | F n p.1 p.2} := by
    cases n with
    | zero => exact measurableSet_eq_fun measurable_fst measurable_snd
    | succ n => exact hGB n
  have hFin (n : ℕ) (x : X) : {y | F n x y}.Finite := by
    cases n with
    | zero => exact (finite_singleton x).subset fun y hy => (show x = y from hy).symm
    | succ n => exact hGFin n x
  let d (n : ℕ) := Classical.choice (DJK.exists_presentedRows (F n) (hB n) (hFin n))
  obtain ⟨a,ha⟩ := stage_chain hF hB d (fun _ _ h => h) hK hKpos
  refine ⟨output a,output_measurable a,output_in_closed_section a ha hKc,?_⟩
  intro x y hxy
  obtain ⟨n,hn⟩ := (hExh x y).mp hxy
  rw [TauCeti.eZero_iff,eventually_atTop]
  exact output_eventually_equal a ha hF (n := n+1) hn

#print axioms finite_flip_selector_of_closed_sections
end InvariantsUniversality.HyperfiniteFlips
