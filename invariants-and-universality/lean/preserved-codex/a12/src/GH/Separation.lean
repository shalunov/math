import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace GH
open Set PiNat MeasureTheory Function
universe u

private theorem branch (P : ℕ → (ℕ → ℕ) → Prop) (h : P 0 0)
    (ext : ∀ n x y, cylinder x n = cylinder y n → P n x → P n y)
    (step : ∀ n x, P n x → ∃ k, P (n+1) (update x n k)) :
    ∃ x, ∀ n, P n x := by
  choose! k hk using step
  let a : ℕ → ℕ → ℕ := Nat.rec 0 fun n x => update x n (k n x)
  have ha (n) : P n (a n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact hk n _ ih
  refine ⟨fun i => a (i+1) i, fun n => ext n (a n) _ ?_ (ha n)⟩
  apply mem_cylinder_iff_eq.mp
  intro i hi
  change a n i = a (i+1) i
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (update_of_ne (by omega : i ≠ n) (k n (a n)) (a n)).trans ih

theorem separate {Z T : Type u} [MeasurableSpace Z] [MeasurableSpace T]
    [StandardBorelSpace Z] [StandardBorelSpace T] (D : ℕ → Set (Z × T))
    (hd : ∀ n, MeasurableSet (D n)) (he : ¬ ∃ z, ∀ n, ∃ t, (z,t) ∈ D n) :
    ∃ C : ℕ → Set Z, (∀ n, MeasurableSet (C n)) ∧
      (∀ n z t, (z,t) ∈ D n → z ∈ C n) ∧ ¬ ∃ z, ∀ n, z ∈ C n := by
  classical
  let := upgradeStandardBorel Z
  by_contra h
  have bad (C : ℕ → Set Z) (hm : ∀ n, MeasurableSet (C n))
      (hc : ∀ n, Prod.fst '' D n ⊆ C n) : ∃ z, ∀ n, z ∈ C n :=
    Classical.byContradiction fun e => h ⟨C,hm,fun n z t d => hc n ⟨(z,t),d,rfl⟩,e⟩
  have ranges (i) : ∃ f : (ℕ → ℕ) → Z, Continuous f ∧ range f = Prod.fst '' D i := by
    have ha := (hd i).analyticSet_image measurable_fst
    rw [AnalyticSet] at ha
    refine ha.resolve_left fun e => ?_
    obtain ⟨z,hz⟩ := bad (fun j => if j = i then ∅ else univ)
      (fun j => by split <;> simp) (by intro j; split; subst j; rw [e]; exact subset_univ _)
    simpa using hz i
  choose f hf ef using ranges
  let g := fun i (x : ℕ → ℕ) => f i fun j => x (Nat.pair i j)
  have hg (i) : Continuous (g i) :=
    (hf i).comp (continuous_pi fun j => continuous_apply _)
  let P := fun n (x : ℕ → ℕ) => ∀ C : ℕ → Set Z, (∀ i, MeasurableSet (C i)) →
    (∀ i, g i '' cylinder x n ⊆ C i) → ∃ z, ∀ i, z ∈ C i
  have init : P 0 0 := by
    intro C hm hc
    apply bad C hm
    intro i
    rw [← ef]
    rintro _ ⟨y,rfl⟩
    exact hc i ⟨fun m => y (Nat.unpair m).2, by simp, by simp [g]⟩
  have step (n) (x) (hp : P n x) : ∃ k, P (n+1) (update x n k) := by
    by_contra! fail
    unfold P at fail
    push Not at fail
    choose C hm hc he' using fail
    let l := (Nat.unpair n).1
    obtain ⟨z,hz⟩ := hp (fun i => if i = l then ⋃ k, C k i else ⋂ k, C k i)
      (fun i => by split; exact .iUnion (fun k => hm k i); exact .iInter (fun k => hm k i)) (by
        intro i
        split
        · rw [← iUnion_cylinder_update x n, image_iUnion]
          exact iUnion_mono fun k => hc k i
        next ne =>
          rintro _ ⟨y,hy,rfl⟩
          refine mem_iInter.mpr fun k => hc k i ⟨update y n k, ?_, ?_⟩
          · intro j hj
            by_cases e : j = n
            · simp [e]
            · simp [update_of_ne e, hy j (by omega)]
          · have d (j) : Nat.pair i j ≠ n := by
              rintro rfl
              simp [l] at ne
            simp [g, update_of_ne (d _)])
    obtain ⟨k,zk⟩ := mem_iUnion.mp (show z ∈ ⋃ k, C k l by simpa using hz l)
    obtain ⟨i,hi⟩ := he' k z
    by_cases e : i = l
    · exact hi (e.symm ▸ zk)
    · exact hi (mem_iInter.mp (show z ∈ ⋂ k, C k i by simpa [e] using hz i) k)
  obtain ⟨x,hx⟩ := branch P init (by intro n x y e; unfold P; rw [e]; exact id) step
  have small (i) (s : Set Z) (hs : IsOpen s) (mem : g i x ∈ s) :
      ∃ n, g i '' cylinder x n ⊆ s := by
    obtain ⟨_,⟨y,n,rfl⟩,hxy,sub⟩ := (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show x ∈ g i ⁻¹' s from mem) (hs.preimage (hg i))
    rw [← mem_cylinder_iff_eq.mp hxy] at sub
    exact ⟨n,image_subset_iff.mpr sub⟩
  apply he
  refine ⟨g 0 x, fun i => ?_⟩
  have eq : g 0 x = g i x := by
    by_contra ne
    obtain ⟨s,t,hs,ht,h0,hi,dis⟩ := t2_separation ne
    obtain ⟨m,hm⟩ := small 0 s hs h0
    obtain ⟨n,hn⟩ := small i t ht hi
    have ni : i ≠ 0 := by rintro rfl; exact ne rfl
    obtain ⟨z,hz⟩ := hx (max m n) (fun j => if j = 0 then s else if j = i then t else univ)
      (by intro j; split_ifs <;> simp [hs.measurableSet, ht.measurableSet]) (by
        intro j
        split_ifs with a b
        · subst j; exact (image_mono (cylinder_anti x (le_max_left ..))).trans hm
        · subst j; exact (image_mono (cylinder_anti x (le_max_right ..))).trans hn
        · exact subset_univ _)
    exact disjoint_left.mp dis (show z ∈ s by simpa using hz 0) (by simpa [ni] using hz i)
  rw [eq]
  obtain ⟨⟨z,t⟩,d,e⟩ := show g i x ∈ Prod.fst '' D i from (ef i) ▸ mem_range_self _
  exact ⟨t,by change z = _ at e; rwa [← e]⟩
end GH
