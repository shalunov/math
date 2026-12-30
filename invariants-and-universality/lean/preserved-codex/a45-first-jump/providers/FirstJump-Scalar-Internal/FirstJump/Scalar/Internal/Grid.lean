import RR.ModelCubeBernoulli
import YuTail

/-! Integer form of the scalar map on internal dyadic meshes.
No induction on external ℕ occurs here. -/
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

scoped infixl:65 " ⊞ " => IU823FO.plus
scoped infixl:70 " ⊠ " => RR.Internal.Rounding.times
scoped infixl:65 " ∸ " => IU823FO.cut

theorem assoc_mul (a b c : N M) : a ⊠ b ⊠ c = a ⊠ (b ⊠ c) := by
  apply D.ind (r:=fun i => a ⊠ b ⊠ i = a ⊠ (b ⊠ i)) _ _ _ c
  · let v := Num.norm (V.root M)
    exact (timesD (Num.const _) v).eq (timesD (Num.const a) (timesD (Num.const b) v))
  · rw [times_zero,times_zero,times_zero]
  intro i ih
  rw [times_s,ih,times_s b,times_add]

scoped instance : Std.Associative (@plus M) := ⟨add_assoc⟩
scoped instance : Std.Commutative (@plus M) := ⟨comm⟩
scoped instance : Std.Associative (@times M) := ⟨assoc_mul⟩
scoped instance : Std.Commutative (@times M) := ⟨times_comm⟩

theorem restore (h : a ≤ b) : a ⊞ (b ∸ a) = b := by
  obtain ⟨t,rfl⟩ := apart h
  rw [Exit.cut_plus]

theorem mul_sub (h : a ≤ b) (c : N M) : (b ⊠ c) ∸ (a ⊠ c) = (b ∸ a) ⊠ c := by
  obtain ⟨t,rfl⟩ := apart h
  rw [add_times,Exit.cut_plus,Exit.cut_plus]

theorem strip_add (h : a ⊞ b ≤ a ⊞ c) : b ≤ c :=
  (total _ _).resolve_right (fun e => nlt h (strictR _ e))

theorem strip_mul (v : 0 < a) (h : b ⊠ a ≤ c ⊠ a) : b ≤ c :=
  (total _ _).resolve_right (fun e => nlt h (strict_times e v))

theorem mul_le (h : a ≤ b) (k : c ≤ d) : a ⊠ c ≤ b ⊠ d := by
  apply ll (times_mono h _)
  rw [times_comm b,times_comm b d]
  exact times_mono k _

theorem oneR (a : N M) : a ⊠ 1 = a := by rw [times_comm,unit_times]
theorem zeroL (a : N M) : 0 ⊠ a = 0 := by rw [times_comm,times_zero]
theorem plus_one (a : N M) : S a = a ⊞ 1 := by rw [show (1 : N M) = S 0 from rfl,ps,p0]

/-- One quarter of the scale equals 2 D³. -/
def quarter (d : N M) := d ⊠ d ⊠ d ⊞ d ⊠ d ⊠ d
def triple (x : N M) := x ⊞ x ⊞ x
def quad (x : N M) := x ⊞ x ⊞ (x ⊞ x)
def five (x : N M) := quad x ⊞ x
def scale (d : N M) := quad (quarter d)
def weight (d b : N M) := b ⊠ (d ∸ b)
def offset (d s t b : N M) := weight d b ⊠ (s ⊠ d ⊞ b ⊠ t)
def numerator (d s t b : N M) := b ⊠ scale d ⊞ offset d s t b

theorem quarter_pos (v : 0 < d) : 0 < quarter d :=
  tll (positive_times (positive_times v v) v) (leP _ _)

theorem scale_pos (v : 0 < d) : 0 < scale d :=
  tll (quarter_pos v) (ll (leP _ _) (leP _ _))

theorem numeratorD (hd : Num A i) (hs : Num A j) (ht : Num A k) (hb : Num A l) :
    Num A (fun z => numerator (i z) (j z) (k z) (l z)) := by
  have c₀ := timesD (timesD hd hd) hd
  have q₀ := c₀.add c₀
  exact (timesD hb ((q₀.add q₀).add (q₀.add q₀))).add
    (timesD (timesD hb (hd.cut hb)) ((timesD hs hd).add (timesD hb ht)))

theorem at_zero (d s t : N M) : numerator d s t 0 = 0 := by
  rw [numerator,offset,weight,zeroL,zeroL,zeroL,p0]

theorem at_end (d s t : N M) : numerator d s t d = d ⊠ scale d := by
  rw [numerator,offset,weight,(cut_le d d).mpr (refl _),times_zero,zeroL,p0]

theorem balance (u : b ≤ c) (v : c ≤ d) :
    weight d c ⊞ (c ∸ b) ⊠ b = weight d b ⊞ (c ∸ b) ⊠ (d ∸ c) := by
  have e : d ∸ b = (c ∸ b) ⊞ (d ∸ c) := by
    apply cancel (a:=b)
    rw [restore (ll u v),← add_assoc,restore u,restore v]
  have h : weight d c = (b ⊞ (c ∸ b)) ⊠ (d ∸ c) := by rw [restore u,weight]
  rw [h,weight,e,add_times,times_add]
  ac_rfl

theorem weight_le (v : b ≤ d) : weight d b ≤ d ⊠ d :=
  mul_le v (by simpa only [restore v] using (leQ b (d ∸ b)))

/-- Exact finite difference of the nonlinear summand, without signed integers. -/
theorem offset_delta (u : b ≤ c) (v : c ≤ d) (s t : N M) :
    offset d s t c ⊞ (c ∸ b) ⊠ (b ⊠ (s ⊠ d ⊞ b ⊠ t)) =
    offset d s t b ⊞ (c ∸ b) ⊠ ((d ∸ c) ⊠ (s ⊠ d ⊞ b ⊠ t) ⊞ weight d c ⊠ t) := by
  have e : c ⊠ t = b ⊠ t ⊞ (c ∸ b) ⊠ t := by rw [← add_times,restore u]
  have k := congrArg (fun z => z ⊠ (s ⊠ d ⊞ b ⊠ t)) (balance u v)
  simp only [add_times] at k
  unfold offset
  rw [e,← add_assoc,times_add (weight d c),times_add (c ∸ b)]
  rw [← assoc_mul (c ∸ b) b,← assoc_mul (c ∸ b) (d ∸ c)]
  rw [add_assoc (weight d b ⊠ _) _ _ |>.symm,← k]
  ac_rfl
theorem negative_le (u : b ≤ d) (j : s ≤ d) (k : t ≤ d) :
    b ⊠ (s ⊠ d ⊞ b ⊠ t) ≤ quarter d := by
  rw [times_add,quarter]
  exact sum_mono (by rw [← assoc_mul];exact mul_le (mul_le u j) (refl _))
    (by rw [← assoc_mul];exact mul_le (mul_le u u) k)

theorem positive_le (u : b ≤ c) (v : c ≤ d) (j : s ≤ d) (k : t ≤ d) :
    (d ∸ c) ⊠ (s ⊠ d ⊞ b ⊠ t) ⊞ weight d c ⊠ t ≤ quarter d := by
  have l : d ∸ c ≤ d := by simpa only [restore v] using (leQ c (d ∸ c))
  rw [times_add,add_assoc]
  apply sum_mono
  · rw [← assoc_mul];exact mul_le (mul_le l j) (refl _)
  have e : (d ∸ c) ⊠ (d ⊠ d) ⊞ c ⊠ d ⊠ d = d ⊠ d ⊠ d := by
    rw [← assoc_mul,← add_times,← add_times,comm (d ∸ c),restore v]
  rw [← e,weight]
  exact sum_mono (mul_le (refl _) (mul_le (ll u v) k)) (mul_le (mul_le (refl _) l) k)

theorem two_sided (u : b ≤ c) (v : c ≤ d) (j : s ≤ d) (k : t ≤ d) :
    numerator d s t b ⊞ (c ∸ b) ⊠ triple (quarter d) ≤ numerator d s t c ∧
    numerator d s t c ≤ numerator d s t b ⊞ (c ∸ b) ⊠ five (quarter d) := by
  have eq₁ := offset_delta u v s t
  have h₁ := monoR (offset d s t c) (mul_le (refl (c ∸ b)) (negative_le (ll u v) j k))
  have h₂ := monoR (offset d s t b) (mul_le (refl (c ∸ b)) (positive_le u v j k))
  rw [eq₁] at h₁
  rw [← eq₁] at h₂
  have w : c ⊠ scale d = b ⊠ scale d ⊞ (c ∸ b) ⊠ scale d := by
    rw [← add_times,restore u]
  have w' : scale d = triple (quarter d) ⊞ quarter d := by
    unfold scale triple quad; ac_rfl
  unfold numerator
  rw [w]
  constructor
  · have h₃ := monoR (b ⊠ scale d ⊞ (c ∸ b) ⊠ triple (quarter d)) (ll (leP _ _) h₁)
    rw [show (c ∸ b) ⊠ scale d = (c ∸ b) ⊠ triple (quarter d) ⊞ (c ∸ b) ⊠ quarter d
          by rw [w',times_add]]
    exact ll (.inl (by ac_rfl)) (ll h₃ (.inl (by ac_rfl)))
  have h₃ := monoR (b ⊠ scale d ⊞ (c ∸ b) ⊠ scale d) (ll (leP _ _) h₂)
  rw [show five (quarter d) = scale d ⊞ quarter d from rfl,times_add]
  exact ll h₃ (.inl (by ac_rfl))

theorem ordered (u : b ≤ c) (v : c ≤ d) (j : s ≤ d) (k : t ≤ d)
    (p : s ≤ x) (q : t ≤ y) : numerator d s t b ≤ numerator d x y c :=
  ll (ll (leP _ _) (two_sided u v j k).1)
    (monoR _ (mul_le (refl _) (sum_mono (mul_le p (refl _)) (mul_le (refl _) q))))

theorem max_image (v : b ≤ d) (j : s ≤ d) (k : t ≤ d) : numerator d s t b ≤ d ⊠ scale d :=
  ll (ordered v (refl _) j k (refl _) (refl _)) (.inl (at_end _ _ _))

theorem coefficients_delta (d b s t x y : N M) :
    numerator d (s ⊞ x) (t ⊞ y) b =
    numerator d s t b ⊞ weight d b ⊠ (x ⊠ d ⊞ b ⊠ y) := by
  simp only [numerator,offset,add_times,times_add]
  ac_rfl

theorem coefficient_width (u : b ≤ d) (s t : N M) :
    numerator d (S s) (S t) b ≤ numerator d s t b ⊞ quarter d := by
  rw [plus_one,plus_one,coefficients_delta,unit_times,oneR,times_add]
  exact monoR _ (sum_mono (mul_le (weight_le u) (refl _)) (mul_le (weight_le u) u))

theorem quarter_scale (d r : N M) : quarter (d ⊠ r) = quarter d ⊠ (r ⊠ r ⊠ r) := by
  rw [quarter,quarter,add_times];ac_rfl

theorem scale_scale (d r : N M) : scale (d ⊠ r) = scale d ⊠ (r ⊠ r ⊠ r) := by
  simp only [scale,quad,quarter_scale,add_times]

theorem homogeneous (u : b ≤ d) (s t r : N M) :
    numerator (d ⊠ r) (s ⊠ r) (t ⊠ r) (b ⊠ r) = numerator d s t b ⊠ (r ⊠ r ⊠ r ⊠ r) := by
  simp only [numerator,scale_scale,offset,weight,mul_sub u,times_add,add_times]
  ac_rfl

end FirstJump.Scalar.Internal
