import Solution.CoverageLower

/-! ## A finite exponential-moment construction of the expanding family -/
noncomputable section
open Finset Cube.Stat Real
namespace Cube.Labels
variable {V I X : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

def uniform (U : Type) [Fintype U] [Nonempty U] : Law U where
  p _ := 1 / (Fintype.card U : ℝ)
  nn _ := by positivity
  total := by
    have h : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
    simp [h.ne']

omit [DecidableEq V] in
lemma resample (i : X) (f : (X → V) → ℝ) :
    (uniform (X → V)).mean f =
      (uniform (X → V)).mean (fun z => (uniform V).mean (fun v => f (Function.update z i v))) := by
  let S : ((X → V) × V) → ((X → V) × V) := fun p =>
    (Function.update p.1 i p.2, p.1 i)
  have hi : Function.Involutive S := by
    rintro ⟨z,v⟩
    simp [S,Function.update_idem]
  let e := hi.toPerm
  let g : (X → V) × V → ℝ := fun p =>
    (uniform (X → V)).p p.1 * ((uniform V).p p.2 * f p.1)
  have h := (Equiv.sum_comp e g).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  conv_lhs =>
    arg 2
    change fun z => f z
    ext z
    rw [← (uniform V).const (f z)]
  simp only [Law.mean,mul_sum]
  exact h

lemma uniform_hits (T : Finset V) :
    (uniform V).mean (fun v => bit (v ∈ T)) = T.card / (Fintype.card V : ℝ) := by
  simp only [Law.mean,uniform,← mul_sum]
  have h : ∑ v : V, bit (v ∈ T) = (T.card:ℝ) := by
    have he (v : V) : bit (v ∈ T) = if v ∈ T then (1:ℝ) else 0 := by
      by_cases k : v ∈ T <;> simp [k]
    simp_rw [he]
    rw [← sum_filter]
    simp
  rw [h]
  ring

def collision (B : Finset X) (z : X → V) :=
  exp ((B.card:ℝ) - (B.image z).card)

lemma single_draw (T : Finset V) {c : ℝ} (hc : 3 * T.card / (Fintype.card V:ℝ) ≤ c) :
    (uniform V).mean (fun v => exp (bit (v ∈ T))) ≤ exp c := by
  have he : exp 1 ≤ 4 := by
    have h : exp (1/2) ≤ 2 :=
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    nlinarith [exp_pos (1/2)]
  have h := (uniform V).mono (g := fun v => exp (bit (v ∈ T)))
    (f := fun v => 1 + 3 * bit (v ∈ T)) (by
      intro v
      by_cases hv : v ∈ T
      · rw [yes hv];linarith
      · simp [hv])
  rw [Law.add,Law.const,Law.scale,uniform_hits] at h
  rw [← mul_div_assoc] at h
  linarith [Real.add_one_le_exp c]

lemma moment (B : Finset X) {c : ℝ}
    (hc : 3 * B.card / (Fintype.card V:ℝ) ≤ c) :
    (uniform (X → V)).mean (collision B) ≤ exp (B.card*c) := by
  have hv : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  induction B using Finset.induction_on with
  | empty =>
    have e : (collision ∅ : (X → V) → ℝ) = fun _ => 1 := by funext z; simp [collision]
    simp [e]
  | @insert i B hi ih =>
    have hc' : 3 * B.card / (Fintype.card V:ℝ) ≤ c := by
      apply le_trans _ hc
      apply div_le_div_of_nonneg_right _ hv.le
      rw [card_insert_of_notMem hi]
      push_cast
      linarith
    rw [resample i]
    have point (z : X → V) :
        (uniform V).mean (fun v => collision (insert i B) (Function.update z i v)) ≤
          exp c * collision B z := by
      have eq (v : V) :
          collision (insert i B) (Function.update z i v) =
            collision B z * exp (bit (v ∈ B.image z)) := by
        have eu : B.image (Function.update z i v) = B.image z := by
          exact image_congr fun j hj => Function.update_of_ne (by rintro rfl; contradiction) v z
        unfold collision
        rw [card_insert_of_notMem hi, image_insert, eu, Function.update_self, ← exp_add]
        congr 1
        by_cases he : v ∈ B.image z
        · rw [insert_eq_of_mem he,yes he];push_cast;ring
        · rw [card_insert_of_notMem he,no he];push_cast;ring
      simp_rw [eq]
      rw [Law.scale,mul_comm (exp c)]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply single_draw
      refine le_trans ?_ hc'
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (card_image_le (s:=B) (f:=z))) (by norm_num)) hv.le
    apply ((uniform (X → V)).mono point).trans
    rw [Law.scale,card_insert_of_notMem hi]
    push_cast
    rw [add_mul,one_mul,exp_add,mul_comm _ (exp c)]
    exact mul_le_mul_of_nonneg_left (ih hc') (exp_pos _).le

variable {d r b L : ℕ}
def testCost (r : ℕ) (K : Finset I) (z : I × Fin d → V) :=
  exp (-(r:ℝ)/2*K.card) * collision (K ×ˢ univ) z

lemma test_bound (hr : 0 < r) (hd : r ≤ d)
    (hs : 12*(L+1)*d^2 ≤ Fintype.card V*r) (K : Finset I) (hk : K.card ≤ L+1) :
    (uniform (I × Fin d → V)).mean (testCost r K) ≤ exp (-(r:ℝ)/4) ^ K.card := by
  have hv : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hd' : (0:ℝ) < d := by exact_mod_cast hr.trans_le hd
  have h : 3 * ((K ×ˢ (univ : Finset (Fin d))).card:ℝ) / Fintype.card V ≤
      (r:ℝ)/(4*d) := by
    rw [card_product,card_univ,Fintype.card_fin,div_le_div_iff₀ hv (by positivity)]
    have ht : 12*K.card*d^2 ≤ Fintype.card V*r :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hk)).trans hs
    have ht' : 12*(K.card:ℝ)*d^2 ≤ (Fintype.card V:ℝ)*r := by exact_mod_cast ht
    push_cast
    linarith
  unfold testCost
  rw [Law.scale]
  apply le_trans (mul_le_mul_of_nonneg_left (moment _ h) (exp_pos _).le)
  rw [← exp_add,← exp_nat_mul,card_product,card_univ,Fintype.card_fin]
  push_cast
  apply le_of_eq
  congr 1
  field_simp
  ring

omit [DecidableEq I] in
lemma sum_codes (hr : (Fintype.card I:ℝ) * exp (-(r:ℝ)/4) ≤ 1/4) :
    (∑ K : Finset I, exp (-(r:ℝ)/4) ^ K.card) < 2 := by
  have h := prod_one_add (f := fun _ : I => exp (-(r:ℝ)/4)) univ
  simp only [prod_const,powerset_univ,card_univ] at h
  rw [← h]
  have e := Real.add_one_le_exp (exp (-(r:ℝ)/4))
  rw [add_comm] at e
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) e _)
  rw [← exp_nat_mul]
  apply lt_of_le_of_lt (exp_le_exp.mpr hr)
  exact lt_of_le_of_lt (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) (by norm_num)

theorem exists_expansion (hr : 0 < r) (he : d = r + b) (hd : d ≤ Fintype.card V)
    (hl : 4*d ≤ r*L) (hs : 12*(L+1)*d^2 ≤ Fintype.card V*r)
    (hm : (Fintype.card I:ℝ) * exp (-(r:ℝ)/4) ≤ 1/4) :
    ∃ A : I → Finset V, Expansion A d r b L := by
  let μ := uniform (I × Fin d → V)
  let D := (univ : Finset (Finset I)).filter fun K => K.card ≤ L+1
  have h : μ.mean (fun z => ∑ K ∈ D, testCost r K z) < 2 := by
    rw [Law.mean_sum]
    refine lt_of_le_of_lt ?_ (sum_codes hm)
    apply le_trans (b := ∑ K ∈ D, exp (-(r:ℝ)/4)^K.card)
    · exact sum_le_sum fun K hk => test_bound hr (by omega) hs K (mem_filter.mp hk).2
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ D) fun _ _ _ => by positivity
  obtain ⟨z,_,hz⟩ := μ.find h
  have pad (i : I) : ∃ t : Finset V, univ.image (fun j => z (i,j)) ⊆ t ∧ t.card = d := by
    apply exists_superset_card_eq _ hd
    apply card_image_le.trans
    simp
  choose A hA sA using pad
  refine ⟨A,sA,hr,he,hl,?_⟩
  intro K hk
  by_cases hn : K = ∅
  · simp [hn]
  have le : testCost r K z < 1 := by
    have h0 : ∅ ∈ D := by simp [D]
    rw [← sum_erase_add _ _ h0] at hz
    have ee : testCost r (∅ : Finset I) z = 1 := by simp [testCost,collision]
    rw [ee] at hz
    have hh : testCost r K z ≤ ∑ J ∈ D.erase ∅, testCost r J z :=
      single_le_sum (s := D.erase ∅) (f := fun J => testCost r J z)
        (fun _ _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
        (mem_erase.mpr ⟨hn,mem_filter.mpr ⟨mem_univ _,hk⟩⟩)
    linarith
  have sub : (K ×ˢ univ).image z ⊆ unionOf A K := by
    intro x hx
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨i,(mem_product.mp hij).1,hA i (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩
  rw [testCost,collision,← exp_add,exp_lt_one_iff,card_product,card_univ,Fintype.card_fin] at le
  have cl : (((K ×ˢ univ).image z).card:ℝ) ≤ (unionOf A K).card :=
    by exact_mod_cast card_le_card sub
  have hd' : (d:ℝ) = r+b := by exact_mod_cast he
  push_cast at le
  rw [hd'] at le
  have u : 2*((b:ℝ)*K.card) + (r:ℝ)*K.card ≤ 2*(unionOf A K).card := by linarith
  exact_mod_cast u

end Cube.Labels

