import FirstJump.Scalar.Internal.Symmetry
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}


/-- The upper and lower determinant numerators share denominator (8D³)².
Only six grid units in the five factors are uncertain. -/
def outerWeight (d b : N M) := S b ⊠ (d ∸ b)
def outerDet (d b c : N M) := d ⊠ (S c ∸ b) ⊠ outerWeight d b ⊠ outerWeight d c
def sixthError (d : N M) := triple (d ⊠ d ⊠ d ⊠ d ⊠ d) ⊞ triple (d ⊠ d ⊠ d ⊠ d ⊠ d)

theorem gap_one (a : x < y) : y ∸ x = (y ∸ S x) ⊞ 1 := by
  apply cancel (a:=x)
  rw [restore (.inr a),comm _ (1:N M),← add_assoc,← plus_one,restore (Sle.mpr a)]

theorem gap_two (a : b < c) : S c ∸ b = (c ∸ S b) ⊞ (1 ⊞ 1) := by
  apply cancel (a:=b)
  rw [restore (ll (.inr a) (.inr (next _))),← add_assoc,← add_assoc,
    add_assoc b,← gap_one a,restore (.inr a),plus_one]

theorem product_error (u : x ≤ a ⊞ p) (v : y ≤ b ⊞ q) (l : a ≤ c) (r : y ≤ d) :
    x ⊠ y ≤ a ⊠ b ⊞ (p ⊠ d ⊞ c ⊠ q) := by
  have w := times_mono u y
  rw [add_times] at w
  have t := mul_le (refl a) v
  rw [times_add] at t
  have h := ll t (monoR _ (times_mono l _))
  refine ll w (ll (sum_mono h (mul_le (refl _) r)) (.inl ?_))
  ac_rfl

theorem cut_self_bound (d b : N M) : d ∸ b ≤ d := by
  rcases total b d with h|h
  · exact ll (leQ _ _) (.inl (restore h))
  rw [(cut_le _ _).mpr (.inr h)]
  exact zle _

theorem weight_error (u : b < d) : outerWeight d b ≤ innerWeight d b ⊞ (d ⊞ d) := by
  have w := product_error (.inl (plus_one b)) (.inl (gap_one u)) (.inr u) (cut_self_bound d b)
  rw [unit_times,oneR] at w
  exact w

theorem det_precision (u : b < c) (v : c < d) :
    outerDet d b c ≤ innerDet d b c ⊞ sixthError d := by
  have a := trans u v
  have b₀ := mul_le (.inr a) (cut_self_bound d (S b))
  have b₁ := mul_le (Sle.mpr v) (cut_self_bound d c)
  have w := product_error (weight_error a) (weight_error v) b₀ b₁
  have y := mul_le (mul_le (Sle.mpr a) (cut_self_bound d b)) b₁
  have t := product_error (.inl (gap_two u)) w (ll (cut_self_bound c (S b)) (.inr v)) y
  have r := mul_le (refl d) t
  simp only [times_add,add_times,unit_times] at r
  refine ll (.inl ?_) (ll r (.inl ?_))
  · unfold outerDet outerWeight;ac_rfl
  unfold innerDet sixthError triple
  ac_rfl

theorem outer_weight_grow (X : Real M) (n m : N M) :
    weight (pow (n ⊞ m)) (rank X (n ⊞ m)) ≤
    outerWeight (pow n) (rank X n) ⊠ (pow m ⊠ pow m) := by
  obtain ⟨l,r⟩ := rank_refines X n m
  have t := cut_mono (.inl (pow_add n m)) l
  rw [mul_sub (.inr (rank_bound _ _))] at t
  refine ll (mul_le (ll (.inr (next _)) r) t) (.inl ?_)
  unfold outerWeight;ac_rfl

theorem outer_det_grow (l : rank X n < rank Z n) (m : N M) :
    det (pow (n ⊞ m)) (rank X (n ⊞ m)) (rank Z (n ⊞ m)) ≤
      outerDet (pow n) (rank X n) (rank Z n) ⊠
      (pow m ⊠ pow m ⊠ pow m) ⊠ (pow m ⊠ pow m ⊠ pow m) := by
  have g := cut_mono (ll (.inr (next _)) (rank_refines Z n m).2) (rank_refines X n m).1
  rw [mul_sub (ll (.inr l) (.inr (next _)))] at g
  have t := mul_le (mul_le (mul_le (.inl (pow_add n m)) g)
    (outer_weight_grow X n m)) (outer_weight_grow Z n m)
  refine ll t (.inl ?_)
  unfold outerDet;ac_rfl

end FirstJump.Scalar.Internal
