import FirstJump.Scalar.Internal.Open
import RR.ModelCubeCompact

/-! Rational upper cuts on native open charges. The strip condition is the
closed interval, including both expansions of either endpoint. -/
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

variable {B : Real M} {ℓ j₀ : N M}

def BoundBy (U : Real M) (j p q : N M) :=
  ∀ n, charge U j n ⊠ q ≤ pow n ⊠ p

theorem boundBy_iff (U : Real M) (j p k : N M) :
    BoundBy U j p (pow k) ↔ RR.Internal.OpenMass.AtMost U j k p := by
  unfold BoundBy RR.Internal.OpenMass.AtMost
  apply forall_congr'
  intro n
  rw [times_comm,times_pow,times_pow]

theorem boundBy_one (U : Real M) (j : N M) : BoundBy U j 1 (pow j) ↔ Bound U j := by
  rw [bound_iff,boundBy_iff]
  exact Iff.rfl

theorem cross_charge (U : Real M) (j : N M) (l : m ≤ n) :
    charge U j m ⊠ pow n ≤ charge U j n ⊠ pow m := by
  obtain ⟨k,rfl⟩ := apart l
  have w := size_mono (stageR U j m) (stageR U j (m ⊞ k)) (m ⊞ k)
    (stage_mono (leP m k))
  rw [size_scale (stageR _ _ _) (stageL _ _ _),← times_pow] at w
  rw [pow_add,show charge U j m ⊠ (pow m ⊠ pow k) =
      pow k ⊠ charge U j m ⊠ pow m by ac_rfl]
  exact times_mono w _

theorem pow_ev (n : N M) : pow (ev n) = pow n ⊠ pow n := pow_add _ _

def eight (M : Model.{u}) := quad ((1:N M) ⊞ 1)
theorem scale_eq (d : N M) : scale d = eight M ⊠ d ⊠ d ⊠ d := by
  simp only [scale,quarter,eight,quad,add_times,unit_times]

def Strip (ℓ : N M) (X : Real M) :=
  ∀ n, pow n ≤ S (rank X n) ⊠ ℓ ∧ pow n ≤ (pow n ∸ rank X n) ⊠ ℓ

theorem strip_approx (v : b ≤ d) (a : d ≤ S b ⊠ ℓ) (z : d ≤ (d ∸ b) ⊠ ℓ)
    (h : 1 ≤ ℓ) :
    d ⊠ d ⊠ (ℓ ∸ 1) ≤ weight d b ⊠ ℓ ⊠ ℓ ⊞ d ⊠ ℓ ⊠ ℓ := by
  let x := b ⊠ ℓ
  let y := (d ∸ b) ⊠ ℓ
  have e : x ⊞ y = d ⊠ ℓ := by unfold x y;rw [← add_times,restore v]
  have u : d ≤ x ⊞ ℓ := by rw [succ_mul] at a;exact a
  have k : d ⊠ (y ∸ d) ≤ (x ⊞ ℓ) ⊠ (y ∸ d) := times_mono u _
  have w : y ∸ d ≤ d ⊠ ℓ := ll (leQ _ _) (ll (.inl (restore z)) (ll (leQ _ _) (.inl e)))
  have s : d ⊠ (ℓ ∸ 1) = x ⊞ (y ∸ d) := by
    apply cancel (a:=d)
    rw [show d ⊞ d ⊠ (ℓ ∸ 1) = d ⊠ ℓ by
      rw [← oneR d] <;> simp only [oneR]
      exact (congrArg (times d) (restore h)).symm.trans
        (by rw [times_add,oneR]) |>.symm]
    rw [← e,← add_assoc,comm d x,add_assoc,restore z]
  rw [assoc_mul,s,times_add]
  rw [add_times] at k
  apply ll (monoR _ k)
  rw [← add_assoc,times_comm d x,← times_add,restore z]
  have p : x ⊠ y = weight d b ⊠ ℓ ⊠ ℓ := by unfold x y weight;ac_rfl
  rw [p]
  exact monoR _ (ll (mul_le (refl _) w) (.inl (by ac_rfl)))

theorem round_down (a : x ⊠ d ≤ y ⊠ d ⊞ e) (l : e < d) : x ≤ y := by
  apply (total _ _).resolve_right
  intro u
  have k := times_mono (Sle.mpr u) d
  rw [succ_mul] at k
  exact nlt (ll k a) (strictR _ l)

theorem strip_arith {k : N M} (l : b ≤ d) (a : d ≤ S b ⊠ ℓ) (z : d ≤ (d ∸ b) ⊠ ℓ)
    (h : 1 ≤ ℓ) (u : weight d b ⊠ x ≤ scale d ⊠ y) (w : y ⊠ q ≤ d ⊠ p)
    (v : x ≤ d ⊠ d) (r : m ⊠ (d ⊠ d) ≤ x ⊠ k) (t : k ⊠ ℓ ⊠ ℓ ⊠ q < d) :
    m ⊠ ((ℓ ∸ 1) ⊠ q) ≤ k ⊠ (eight M ⊠ ℓ ⊠ ℓ ⊠ p) := by
  let c := d ⊠ d ⊠ d
  have d₀ := llt (zle _) t
  have j := times_mono (strip_approx l a z h) (x ⊠ k ⊠ q)
  rw [add_times] at j
  have f : m ⊠ ((ℓ ∸ 1) ⊠ q) ⊠ d ⊠ c ≤ d ⊠ d ⊠ (ℓ ∸ 1) ⊠ (x ⊠ k ⊠ q) := by
    apply ll _ (mul_le (refl _) (times_mono r q))
    exact .inl (by unfold c;ac_rfl)
  have g := times_mono u (ℓ ⊠ ℓ ⊠ k ⊠ q)
  have i := times_mono w (scale d ⊠ ℓ ⊠ ℓ ⊠ k)
  have A : weight d b ⊠ ℓ ⊠ ℓ ⊠ (x ⊠ k ⊠ q) ≤
      k ⊠ (eight M ⊠ ℓ ⊠ ℓ ⊠ p) ⊠ d ⊠ c := by
    exact ll (.inl (by ac_rfl)) (ll g (ll (.inl (by ac_rfl))
      (ll i (.inl (by rw [scale_eq];unfold c;ac_rfl)))))
  have B : d ⊠ ℓ ⊠ ℓ ⊠ (x ⊠ k ⊠ q) ≤ k ⊠ ℓ ⊠ ℓ ⊠ q ⊠ c := by
    exact ll (mul_le (refl _) (times_mono (times_mono v _) _)) (.inl (by unfold c;ac_rfl))
  apply round_down _ t
  apply strip_mul (positive_times (positive_times d₀ d₀) d₀)
  rw [add_times]
  exact ll f (ll j (sum_mono A B))

theorem OneLaw.strip_bound (v : OneLaw X U B) (a : Strip ℓ X) (l : 1 ≤ ℓ)
    (w : BoundBy U j₀ p q) : BoundBy B j₀ (eight M ⊠ ℓ ⊠ ℓ ⊠ p) ((ℓ ∸ 1) ⊠ q) := by
  intro k
  let n := k ⊞ (pow k ⊠ ℓ ⊠ ℓ ⊠ q)
  have t : pow k ⊠ ℓ ⊠ ℓ ⊠ q < pow n := llt (leQ _ _) (depth_large n)
  have r := cross_charge B j₀ (m:=k) (n:=ev n) (ll (leP _ _) (leP _ _))
  have z := charge_le B j₀ (ev n)
  rw [pow_ev] at r z
  exact strip_arith (.inr (rank_bound X n)) (a n).1 (a n).2 l
    (v.charge_bound _ _) (w n) z r t

/-- The denominator comes from the product of the five lower endpoint factors
b, 1-b, c, 1-c and c-b, with the last factor clipped to zero. -/
def innerWeight (d b : N M) := b ⊠ (d ∸ S b)
def innerDet (d b c : N M) := d ⊠ (c ∸ S b) ⊠ innerWeight d b ⊠ innerWeight d c

theorem cut_mono {w₀ : N M} (a : x ≤ y) (b : w₀ ≤ z) : x ∸ z ≤ y ∸ w₀ := by
  rcases total x z with u|u
  · rw [(cut_le _ _).mpr u];exact zle _
  apply strip_add (a:=w₀)
  rw [restore (ll b (ll (.inr u) a))]
  exact ll (monoL _ b) (ll (.inl (restore (.inr u))) a)

theorem weight_grow (X : Real M) (n m : N M) :
    innerWeight (pow n) (rank X n) ⊠ (pow m ⊠ pow m) ≤
      weight (pow (n ⊞ m)) (rank X (n ⊞ m)) := by
  obtain ⟨l,r⟩ := rank_refines X n m
  have t := cut_mono (a:=.inl (pow_add n m).symm) (ll (.inr (next _)) r)
  rw [mul_sub (Sle.mpr (rank_bound X n))] at t
  refine ll (.inl ?_) (mul_le l t)
  unfold innerWeight;ac_rfl

theorem det_grow (l : rank X n < rank Z n) (m : N M) :
    innerDet (pow n) (rank X n) (rank Z n) ⊠
      (pow m ⊠ pow m ⊠ pow m) ⊠ (pow m ⊠ pow m ⊠ pow m) ≤
      det (pow (n ⊞ m)) (rank X (n ⊞ m)) (rank Z (n ⊞ m)) := by
  have g := cut_mono (rank_refines Z n m).1 (ll (.inr (next _)) (rank_refines X n m).2)
  rw [mul_sub (Sle.mpr l)] at g
  have t := mul_le (mul_le (mul_le (.inl (pow_add n m).symm) g)
    (weight_grow X n m)) (weight_grow Z n m)
  refine ll (.inl ?_) t
  unfold innerDet;ac_rfl

theorem det_ratio (l : rank X n < rank Z n) (m : N M)
    (v : det (pow (n ⊞ m)) (rank X (n ⊞ m)) (rank Z (n ⊞ m)) ⊠ a ≤
      scale (pow (n ⊞ m)) ⊠ scale (pow (n ⊞ m)) ⊠ b) :
    innerDet (pow n) (rank X n) (rank Z n) ⊠ a ≤ scale (pow n) ⊠ scale (pow n) ⊠ b := by
  have u := ll (times_mono (det_grow l m) _) v
  rw [pow_add,scale_scale] at u
  have p := pow_pos m
  have w := positive_times (positive_times p p) p
  apply strip_mul (positive_times w w)
  exact ll (.inl (by ac_rfl)) (ll u (.inl (by ac_rfl)))

/-- The exact inverse-determinant cut. Each separating pair of cylinders
certifies an upper bound, improving with finer internal prefixes. -/
theorem TwoLaw.density (v : TwoLaw X Z U B) (w : BoundBy U j₀ p q)
    (l : rank X n < rank Z n) :
    BoundBy B j₀ (scale (pow n) ⊠ scale (pow n) ⊠ p)
      (innerDet (pow n) (rank X n) (rank Z n) ⊠ q) := by
  intro m
  let k := ev (n ⊞ m)
  have z := cross_charge B j₀ (m:=m) (n:=k) (ll (leQ _ _) (leP _ _))
  have r := v.charge_bound (.inr (rank_persists l (leP n m))) j₀
  have t := det_ratio l m r
  have a := times_mono z (innerDet (pow n) (rank X n) (rank Z n) ⊠ q)
  have b := times_mono t (q ⊠ pow m)
  have c := times_mono (w k) (scale (pow n) ⊠ scale (pow n) ⊠ pow m)
  apply strip_mul (pow_pos k)
  exact ll (.inl (by ac_rfl)) (ll a (ll (.inl (by ac_rfl))
    (ll b (ll (.inl (by ac_rfl)) (ll c (.inl (by ac_rfl)))))))

end FirstJump.Scalar.Internal
