import Solution.Lower
noncomputable section
open Finset Cube.Stat
namespace Cube.Labels
variable {V I : Type} [DecidableEq V] [DecidableEq I] [Fintype V] [Fintype I]
  {A : I → Finset V} {d r b L a : ℕ}

def testSet (z : Draw V) := univ.filter fun i => ({i} : Finset V) ∈ rings z

lemma flat (z : Draw V) (U : V → Rows V)
    (h : ∀ i, U i ∈ axes (fun _ => 0) i) (he : univ.biUnion U = rings z)
    (S : Finset V) :
    (S ∩ testSet z).Nonempty ↔ S ∈ rings z := by
  unfold testSet
  rw [← he]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨hiS,ht⟩ := mem_inter.mp hi
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp ht).2
    have e := (mem_filter.mp (h j)).2
    have ji := mem_singleton.mp (e.1 _ hj)
    subst j
    exact mem_biUnion.mpr ⟨i,mem_univ _,e.2 _ hj S hiS le_rfl⟩
  · intro hs
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs
    have e := (mem_filter.mp (h i)).2
    exact ⟨i,mem_inter.mpr ⟨e.1 _ hi,mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr
      ⟨i,mem_univ _,e.2 _ hi {i} (mem_singleton_self _) le_rfl⟩⟩⟩⟩

def wrong (A : I → Finset V) (J : Finset I) (i : I) (E : Finset V) : ℝ :=
  bit (i ∈ J ↔ (A i ∩ E).Nonempty)

omit [Fintype I] in
lemma threshold_test {J : Finset I} {w : Finset V → ℝ} (hd : 0 < (d:ℝ))
    (hw : ∀ E, 0 ≤ w E) (lo : ∀ i ∈ J, coverage w (A i) ≤ d/2)
    (hi : ∀ i ∉ J, (d:ℝ) ≤ coverage w (A i)) :
    ∃ ν : Law (Draw V), ∀ i, ν.mean (fun z => wrong A J i (testSet z)) ≤ 47/100 := by
  obtain ⟨ν,hn,hx⟩ := clock_law (f := fun _ => 0) (b := fun _ => 1/(d:ℝ)) hw
    (fun _ => by positivity) (fun _ _ _ => le_rfl)
  refine ⟨ν, fun i => ?_⟩
  have changeTest : ν.mean (fun z => wrong A J i (testSet z)) ≤
      ν.mean (fun z => bit (i ∈ J ↔ A i ∈ rings z)) := by
    apply ν.mono_pos
    intro z hz
    obtain ⟨U,hu,he⟩ := hn z hz
    rw [wrong,flat z U hu he]
  apply changeTest.trans
  by_cases h : i ∈ J
  · have ha : 1/(d:ℝ)*coverage w (A i) ≤ 5/8 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hd]
      linarith [lo i h]
    have hb := small_exp ha
    rw [← hx] at hb
    have e (z : Draw V) : bit (i ∈ J ↔ A i ∈ rings z) = 1 - bit (A i ∉ rings z) := by
      by_cases g : A i ∈ rings z <;> simp [bit,h,g]
    simp_rw [e]
    rw [Law.sub,Law.const]
    linarith
  · simp only [h,false_iff]
    rw [hx]
    apply large_exp
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith [hi i h]

def encodes (A : I → Finset V) (J : Finset I) (E : Fin a → Finset V) :=
  ∀ i, 2 * (∑ j, wrong A J i (E j)) < (a:ℝ)

omit [DecidableEq I] in
theorem compress {J : Finset I} (n : 0 < Fintype.card I)
    (ha : rounds (1 / (Fintype.card I:ℝ)) a) (ν : Law (Draw V))
    (h : ∀ i, ν.mean (fun z => wrong A J i (testSet z)) ≤ 47/100) :
    ∃ E : Fin a → Finset V, encodes A J E := by
  let err := fun (z : Fin a → Draw V) i =>
    bit ((a:ℝ) ≤ 2 * ∑ j, wrong A J i (testSet (z j)))
  have hn : 0 < (Fintype.card I:ℝ) := by exact_mod_cast n
  have ht : (ν.iid a).mean (fun z => ∑ i, err z i) < 1 := by
    rw [Law.mean_sum]
    apply lt_of_le_of_lt (b := ∑ _i : I, (1/(Fintype.card I:ℝ))/200)
    · apply sum_le_sum
      intro i _
      exact amplify ν (fun z => wrong A J i (testSet z))
        (fun z => by unfold wrong bit;split <;> simp) (h i) (by positivity) ha
    · rw [sum_const,card_univ,nsmul_eq_mul]
      field_simp
      linarith
  obtain ⟨z,_,hz⟩ := (ν.iid a).find ht
  refine ⟨fun j => testSet (z j),fun i => ?_⟩
  have he : err z i < 1 := lt_of_le_of_lt
    (single_le_sum (f := err z) (fun _ _ => bit_nn _) (mem_univ i)) hz
  by_contra! hh
  unfold err at he
  rw [yes hh] at he
  exact lt_irrefl _ he

omit [Fintype V] [Fintype I] in
lemma unique_code {J K : Finset I} {E : Fin a → Finset V} (h : encodes A J E) (k : encodes A K E) :
    J = K := by
  ext i
  by_contra hn
  have add (j : Fin a) : wrong A J i (E j) + wrong A K i (E j) = 1 := by
    by_cases hj : i ∈ J <;> by_cases hk : i ∈ K <;> by_cases g : (A i ∩ E j).Nonempty <;>
      simp [wrong,bit,hj,hk,g] at hn ⊢
  have eq := sum_congr (s₁ := univ) rfl fun j _ => add j
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at eq
  linarith [h i,k i]

/-- Unrestricted real-weight coverage needs a factor greater than d/(2r)
    for some labeling whenever M exceeds n times the number of clock copies. -/
theorem coverage_lower (e : Expansion A d r b L) (hn : 0 < Fintype.card I)
    (ha : rounds (1 / (Fintype.card I:ℝ)) a)
    (many : Fintype.card V * a < Fintype.card I) :
    ∃ M : Matroid V, M.E = Set.univ ∧
      ¬ ∃ w : Finset V → ℝ, (∀ E, 0 ≤ w E) ∧ ∀ i,
        (rankLabel A M i:ℝ) ≤ coverage w (A i) ∧
        coverage w (A i) ≤ (d:ℝ)/(2*r) * rankLabel A M i := by
  by_contra! h
  have hr : 0 < (r:ℝ) := by exact_mod_cast e.pos
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by have := e.pos;have := e.diff;omega)
  have ex (J : Finset I) : ∃ E : Fin a → Finset V, encodes A J E := by
    obtain ⟨M,hM,el⟩ := realized e J
    specialize h M hM
    rw [el] at h
    obtain ⟨w,h1,h2⟩ := h
    have lo (i) (hi : i ∈ J) : coverage w (A i) ≤ d/2 := by
      have x := (h2 i).2
      simp only [label,ite_eq_left hi] at x
      apply x.trans
      exact le_of_eq (by field_simp)
    have hi (i) (hi : i ∉ J) : (d:ℝ) ≤ coverage w (A i) := by
      simpa [label,hi] using (h2 i).1
    obtain ⟨ν,hν⟩ := threshold_test hd h1 lo hi
    exact compress hn ha ν hν
  choose code hc using ex
  have inj : Function.Injective code := by
    intro J K he
    exact unique_code (he ▸ hc J : encodes A J (code K)) (hc K)
  have hcard := Fintype.card_le_of_injective code inj
  rw [Fintype.card_fun,Fintype.card_finset,Fintype.card_finset,Fintype.card_fin,← pow_mul] at hcard
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) many).not_ge hcard
end Cube.Labels
