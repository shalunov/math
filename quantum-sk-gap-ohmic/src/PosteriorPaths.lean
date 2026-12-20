module
public import PosteriorArrays


/-! Network -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Trail (ι : Type) := ℕ → ι
abbrev Toll (ι : Type) := Trail ι → Trail ι → ℝ

omit [DecidableEq ι] in
def net : ℕ → ι → ι → Toll ι → ℝ :=
  Nat.rec (motive:=fun _ => ι → ι → Toll ι → ℝ) (fun a b f => f (fun _ => a) (fun _ => b))
    (fun q F a b f => ∑ u, ∑ v, F a u (fun i j =>
      f (Function.update i (q+1) v) (Function.update j (q+1) b)))

omit [DecidableEq ι] in
theorem netZero (a b : ι) (f : Toll ι) :
    net 0 a b f = f (fun _ => a) (fun _ => b) := rfl
omit [DecidableEq ι] in
theorem netNext (q : ℕ) (a b : ι) (f : Toll ι) :
    net (q+1) a b f = ∑ u, ∑ v, net q a u (fun i j =>
      f (Function.update i (q+1) v) (Function.update j (q+1) b)) := rfl

omit [DecidableEq ι] in
theorem netEndpoints {q : ℕ} {a b : ι} {f g : Toll ι}
    (h : ∀ i j, i 0 = a → j q = b → f i j ≤ g i j) : net q a b f ≤ net q a b g := by
  induction q generalizing f g b with
  | zero => exact h _ _ rfl rfl
  | succ q ih =>
    rw [netNext,netNext]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => ih fun i j e _ =>
      h _ _ (by simpa using e) (Function.update_self ..)

omit [DecidableEq ι] in
theorem netCongr {q : ℕ} {a b : ι} {f g : Toll ι}
    (h : ∀ i j, j q = b → f i j = g i j) : net q a b f = net q a b g :=
  le_antisymm (netEndpoints fun i j _ e => (h i j e).le) (netEndpoints fun i j _ e => (h i j e).ge)

omit [DecidableEq ι] in
theorem netAbs (q : ℕ) (a b : ι) (f : Toll ι) :
    |net q a b f| ≤ net q a b (fun i j => |f i j|) := by
  induction q generalizing f b with
  | zero => exact le_rfl
  | succ q ih =>
    rw [netNext,netNext]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ih u _))

omit [DecidableEq ι] in
theorem netMul (q : ℕ) (a b : ι) (c : ℝ) (f : Toll ι) :
    net q a b (fun i j => f i j * c) = net q a b f * c := by
  induction q generalizing b f with
  | zero => rfl
  | succ q ih =>
    rw [netNext,netNext]
    simp only [ih,sum_mul]

omit [DecidableEq ι] in
theorem netAdd (q : ℕ) (a b : ι) (f g : Toll ι) :
    net q a b (fun i j => f i j + g i j) = net q a b f + net q a b g := by
  induction q generalizing b f g with
  | zero => rfl
  | succ q ih =>
    simp only [netNext,ih,sum_add_distrib]

omit [DecidableEq ι] in
theorem netSum {α : Type} (s : Finset α) (q : ℕ) (a b : ι) (f : α → Toll ι) :
    net q a b (fun i j => ∑ t ∈ s, f t i j) = ∑ t ∈ s, net q a b (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using netMul q a b 0 (fun _ _ => 1)
  | @insert x s h ih => simp only [sum_insert h,netAdd,ih]
end Marked
end
end

/-! Loads -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Rung (ι : Type) := ℕ → Matrix ι ι ℝ
def loadX (M B : Rung ι) (q : ℕ) (i j : Trail ι) :=
  (∏ r ∈ range q, M r (i r) (j r) * B (r+1) (j r) (i (r+1))) * M q (i q) (j q)

omit [Fintype ι] [DecidableEq ι] in
theorem loadNN {M B : Rung ι} (m : ∀ r, nn (M r)) (b : ∀ r, nn (B r))
    (q : ℕ) (i j : Trail ι) : 0 ≤ loadX M B q i j :=
  mul_nonneg (prod_nonneg fun _ _ => mul_nonneg (m _ _ _) (b _ _ _)) (m _ _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem loadStep (M B : Rung ι) (q : ℕ) (i j : Trail ι) (u v : ι) :
    loadX M B (q+1) (Function.update i (q+1) u) (Function.update j (q+1) v) =
      loadX M B q i j * (B (q+1) (j q) u * M (q+1) u v) := by
  unfold loadX
  rw [prod_range_succ]
  simp only [Function.update_self, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self q)),mul_assoc]
  congr 1
  apply prod_congr rfl
  intro r hr
  have := mem_range.mp hr
  simp only [Function.update_of_ne (by omega : r ≠ q+1),
    Function.update_of_ne (by omega : r+1 ≠ q+1)]

variable {R : Type*} [Ring R] [Algebra ℝ R]
omit [Algebra ℝ R] in
theorem frontCongr {q : ℕ} {L : R} {A B : ℕ → R} (h : ∀ r ≤ q, A r = B r) :
    front L A q = front L B q := by
  induction q with
  | zero => exact h 0 le_rfl
  | succ q ih =>
    change front L A q * L * A (q+1) = front L B q * L * B (q+1)
    rw [ih (fun _ e => h _ (Nat.le_succ_of_le e)),h _ le_rfl]

def ticket (p : Clock R) (A : ι → ι → R) (E B : Matrix ι ι ℝ) (q : ℕ) : Toll ι :=
  fun i j => loadX (fun _ => E) (fun _ => B) q i j * signed p (fun r => A (i r) (j r)) q

theorem networkWord (A : ι → ι → R) (E B : Matrix ι ι ℝ) (L : R) (q : ℕ)
    (a b : ι) (f : R →ₗ[ℝ] ℝ) :
    f (term A E B L q a b) = net q a b (fun i j =>
      loadX (fun _ => E) (fun _ => B) q i j * f (front L (fun r => A (i r) (j r)) q)) := by
  induction q generalizing b f with
  | zero => simp [term,netZero,loadX,front,insertLinks]
  | succ q ih =>
    rw [show term A E B L (q+1) = term A E B L q * bridge B L * insertLinks A E by
      simp only [term,pow_succ,mul_assoc],mul_apply,netNext]
    simp only [mul_apply,Finset.sum_mul,map_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    let g : R →ₗ[ℝ] ℝ := f.comp ((LinearMap.mulRight ℝ (insertLinks A E v b)).comp
      (LinearMap.mulRight ℝ (bridge B L u v)))
    change g (term A E B L q a u) = _
    rw [ih]
    apply netCongr
    intro i j e
    rw [loadStep,e]
    let C := fun r => A (Function.update i (q+1) v r) (Function.update j (q+1) b r)
    have s : front L C q = front L (fun r => A (i r) (j r)) q := by
      apply frontCongr
      intro r hr
      simp only [C,Function.update_of_ne (by omega : r ≠ q+1)]
    change _ = _ * f (front L C q * L * C (q+1))
    rw [s]
    simp only [C,Function.update_self,g,LinearMap.comp_apply,LinearMap.mulRight_apply,
      bridge,insertLinks,of_apply,mul_smul_comm,map_smul,smul_eq_mul]
    ring

theorem networkCoeff (p : Clock R) (A : ι → ι → R) (E B : Matrix ι ι ℝ) (q : ℕ)
    (a b : ι) : coeff p A E B (p.T-p.D) q a b = net q a b (ticket p A E B q) :=
  networkWord A E B _ q a b p.φ

end Marked
end
end

/-! Retain -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {ι : Type}

def widthX (q : ℕ) := 2*(q:ℝ)+1
def keptX (q : ℕ) (x : ℝ) := x / widthX q

theorem smallRecord (q t : ℕ) (l : q ≤ t+1) {x s : ℝ} (h : |x| ≤ s) :
    localize t (x,keptX q x,s) := by
  have p : 0 < widthX q := by unfold widthX; positivity
  have a : 1 ≤ widthX q := by unfold widthX; linarith [Nat.cast_nonneg (α:=ℝ) q]
  refine ⟨?_,h,?_⟩
  · change |x| ≤ span t * |x / widthX q|
    have r : widthX q ≤ span t := by
      unfold widthX span
      linarith [show (q:ℝ) ≤ t+1 by exact_mod_cast l, Nat.cast_nonneg (α:=ℝ) t]
    apply le_trans _ (mul_le_mul_of_nonneg_right r (abs_nonneg _))
    rw [abs_div,abs_of_pos p,mul_div_cancel₀ _ p.ne']
  · change |x / widthX q| ≤ s
    rw [abs_div,abs_of_pos p]
    exact (div_le_self (abs_nonneg _) a).trans h

theorem selectLink (x : ι → ℝ) (i j : Trail ι) (q : ℕ) :
    let z := keptX q (x (j q)-x (i 0))
    (∃ r ∈ range (q+1), |z| ≤ |x (i r)-x (j r)|) ∨
      ∃ k ∈ Finset.Ico 1 (q+1), |z| ≤ |x (j (k-1))-x (i k)| := by
  intro z
  by_contra! h
  have a : 0 < |z| := (abs_nonneg _).trans_lt (h.1 0 (mem_range.mpr (by omega)))
  have t (r : ℕ) (l : r ≤ q) : |x (i 0)-x (j r)| < (2*(r:ℝ)+1)*|z| := by
    induction r with
    | zero => simpa using h.1 0 (mem_range.mpr (by omega))
    | succ r ih =>
      have u := h.1 (r+1) (mem_range.mpr (by omega))
      have v := h.2 (r+1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
      simp only [Nat.add_sub_cancel] at v
      push_cast
      linarith [ih (by omega),abs_sub_le (x (i 0)) (x (j r)) (x (i (r+1))),
        abs_sub_le (x (i 0)) (x (i (r+1))) (x (j (r+1)))]
  have b : 0 < widthX q := by unfold widthX; positivity
  have k : |x (i 0)-x (j q)| = widthX q * |z| := by
    rw [abs_sub_comm]
    unfold z keptX
    rw [abs_div,abs_of_pos b,mul_div_cancel₀ _ b.ne']
  exact (t q le_rfl).not_ge k.ge

theorem splitLoad (M B : Rung ι) (q : ℕ) (i j : Trail ι) :
    loadX M B q i j = (∏ r ∈ range (q+1), M r (i r) (j r)) *
      ∏ r ∈ range q, B (r+1) (j r) (i (r+1)) := by
  rw [loadX,prod_mul_distrib,prod_range_succ]
  ring

theorem singleFactor {f g : ℕ → ℝ} {c : ℝ} {r q : ℕ} (l : r < q)
    (h : f r = g r * c) (o : ∀ k, k ≠ r → f k = g k) :
    (∏ k ∈ range q, f k) = (∏ k ∈ range q, g k) * c := by
  rw [← prod_erase_mul _ _ (mem_range.mpr l),← prod_erase_mul _ g (mem_range.mpr l),
    h,mul_assoc]
  rw [prod_congr (s₂:=(range q).erase r) rfl (fun k hk => o k (mem_erase.mp hk).1)]

theorem changeFree (M B : Rung ι) (q : ℕ) (i j : Trail ι) (T : Matrix ι ι ℝ)
    {r : ℕ} (l : r ≤ q) {c : ℝ} (h : M r (i r) (j r) = T (i r) (j r) * c) :
    loadX M B q i j = loadX (Function.update M r T) B q i j * c := by
  rw [splitLoad,splitLoad,mul_right_comm _ _ c]
  congr 1
  apply singleFactor (r:=r) (by omega)
  · simpa using h
  · intro k e; rw [Function.update_of_ne e]

theorem changeBath (M B : Rung ι) (q : ℕ) (i j : Trail ι) (T : Matrix ι ι ℝ)
    {k : ℕ} (a : 0 < k) (l : k ≤ q) {c : ℝ}
    (h : B k (j (k-1)) (i k) = T (j (k-1)) (i k) * c) :
    loadX M B q i j = loadX M (Function.update B k T) q i j * c := by
  rw [splitLoad,splitLoad,mul_assoc]
  congr 1
  apply singleFactor (r:=k-1) (by omega)
  · simpa only [Nat.sub_add_cancel a,Function.update_self] using h
  · intro r e; rw [Function.update_of_ne (by omega : r+1 ≠ k)]

end Marked
end
end

/-! Seal -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {N L : ℕ} (p : Scheme n N L)

def slowX := bathMatrix p.x p.δ (free p.Γ)
def noiseX := noiseKernel p.E p.B
def rerouteX := slowX p * noiseX p * slowX p
def removedX : Matrix (SiteX n) (SiteX n) ℝ := Matrix.of fun _ _ => 1

def freeAt (r : ℕ) := Function.update (fun _ => p.E) r (slowX p)
def freePair (r s : ℕ) := Function.update (freeAt p r) s (slowX p)
def bathAt (k : ℕ) := Function.update (fun _ => p.B) k (removedX (n:=n))

theorem slowNN : nn (slowX p) := fun _ _ => mul_nonneg p.b.le (Real.exp_pos _).le
theorem noiseXnn : nn (noiseX p) :=
  fun i j => tsum_nonneg fun m => noise_positive (free_positive p) (bath_positive p) m i j
theorem rerouteXnn : nn (rerouteX p) := by
  intro i j
  rw [rerouteX,mul_apply]
  apply sum_nonneg
  intro k _
  rw [mul_apply]
  exact mul_nonneg (sum_nonneg fun r _ => mul_nonneg (slowNN p _ _) (noiseXnn p _ _)) (slowNN p _ _)

theorem freeAtNN (r t : ℕ) : nn (freeAt p r t) := by
  by_cases e : t = r
  · simpa [e,freeAt] using slowNN p
  · rw [freeAt,Function.update_of_ne e]; exact free_positive p

theorem pairNN (r s t : ℕ) : nn (freePair p r s t) := by
  by_cases e : t = s
  · simpa [e,freePair] using slowNN p
  · rw [freePair,Function.update_of_ne e]; exact freeAtNN p r t

theorem bathAtNN (k t : ℕ) : nn (bathAt p k t) := by
  by_cases e : t = k
  · rw [e,bathAt,Function.update_self]; exact fun _ _ => zero_le_one
  · rw [bathAt,Function.update_of_ne e]; exact bath_positive p

def slowUnit (i j : SiteX n) := free p.Γ (p.x j - p.x i)
theorem slowIdent (i j : SiteX n) : slowX p i j = p.δ * slowUnit p i j := by
  simp only [slowX,bathMatrix,of_apply,slowUnit,free,abs_sub_comm (p.x i) (p.x j)]
theorem slowSym (i j : SiteX n) : slowX p i j = slowX p j i := slowIdent p i j

theorem splitFree (i j : SiteX n) : p.E i j = slowX p i j * slowUnit p i j := by
  rw [slowIdent]
  simp only [Scheme.E,freeMatrix,bathMatrix,of_apply,slowUnit,free,abs_sub_comm (p.x i) (p.x j),
    mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem slowMark (i j u : SiteX n) :
    Real.sqrt p.δ * slowUnit p i j * weightMark p i j u ≤ 2 * slowX p i u := by
  rw [slowIdent,weightMark]
  have z := smear_bound p.a.le (p.x j-p.x i) (p.x u-p.x i)
  have t := mul_le_mul_of_nonneg_left z p.b.le
  have f : free (2*p.Γ) (p.x j-p.x i) =
      slowUnit p i j * slowUnit p i j := by
    unfold slowUnit free
    rw [← Real.exp_add]
    congr 1
    ring
  rw [f] at t
  apply le_of_mul_le_mul_left _ (show 0 < slowUnit p i j from Real.exp_pos _)
  change p.δ * (slowUnit p i j * slowUnit p i j * _) ≤
    p.δ * (2 * slowUnit p i j * slowUnit p i u) at t
  rw [show Real.sqrt p.δ * slowUnit p i j * (Real.sqrt p.δ * smear p.Γ
      (p.x j-p.x i) (p.x u-p.x i)) =
      p.δ * (slowUnit p i j * smear p.Γ (p.x j-p.x i) (p.x u-p.x i)) by
        rw [mul_mul_mul_comm,Real.mul_self_sqrt p.b.le]]
  linarith

variable (i j : Trail (SiteX n))

theorem twoSmears (r s : ℕ) :
    p.δ * slowUnit p (i r) (j r) * slowUnit p (i s) (j s) *
      tariff (noiseX p) (markWeights p i j) r s ≤ 4 * rerouteX p (i r) (i s) := by
  rw [tariff,rerouteX,Matrix.mul_assoc]
  simp only [dotProduct,mulVec,mul_apply,Finset.mul_sum]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  have n0 := noiseXnn p u v
  have r0 : 0 ≤ slowUnit p (i r) (j r) := (Real.exp_pos _).le
  have s0 : 0 ≤ slowUnit p (i s) (j s) := (Real.exp_pos _).le
  have a := mul_le_mul (slowMark p (i r) (j r) u) (slowMark p (i s) (j s) v)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) s0) (weight_positive p i j s v))
    (mul_nonneg zero_le_two (slowNN p _ _))
  rw [slowSym p v (i s)]
  simp only [markWeights]
  have b := mul_le_mul_of_nonneg_left a n0
  rw [show p.δ = Real.sqrt p.δ * Real.sqrt p.δ from (Real.mul_self_sqrt p.b.le).symm]
  linarith

end Marked
end
end

/-! ChargePair -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {N L : ℕ} (p : Scheme n N L)

variable (i j : Trail (SiteX n)) (q : ℕ)
def originalX := loadX (fun _ => p.E) (fun _ => p.B) q i j
def bypassX (k r s : ℕ) :=
  loadX (freePair p r s) (bathAt p k) q i j * (4 * rerouteX p (i r) (i s))
def shortFreeX (r : ℕ) := loadX (freeAt p r) (fun _ => p.B) q i j
def savedX (z : ℝ) := free p.Γ z + p.K z
def cutsX (k : ℕ) := 2*((q:ℝ)+1)^2 * straddle q k (bypassX p i j q k)
def allLoads :=
  (∑ r ∈ range (q+1), shortFreeX p i j q r) + ∑ k ∈ Finset.Ico 1 (q+1), cutsX p i j q k

theorem originalNN : 0 ≤ originalX p i j q :=
  loadNN (fun _ => free_positive p) (fun _ => bath_positive p) _ _ _
theorem bypassNN (k r s : ℕ) : 0 ≤ bypassX p i j q k r s :=
  mul_nonneg (loadNN (pairNN p r s) (bathAtNN p k) _ _ _)
    (mul_nonneg (by norm_num) (rerouteXnn p _ _))
theorem shortNN (r : ℕ) : 0 ≤ shortFreeX p i j q r :=
  loadNN (freeAtNN p r) (fun _ => bath_positive p) _ _ _
theorem cutsNN (k : ℕ) : 0 ≤ cutsX p i j q k :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => bypassNN p i j q _ _ _)

theorem chargeOne (hi : Integrable p.K) {z : ℝ} {r : ℕ} (hr : r ≤ q)
    (big : |z| ≤ |p.x (i r) - p.x (j r)|) :
    originalX p i j q ≤ allLoads p i j q * savedX p z := by
  have u : shortFreeX p i j q r ≤ allLoads p i j q :=
    (single_le_sum (f:=shortFreeX p i j q) (fun t _ => shortNN p i j q t) (mem_range.mpr
      (by omega : r < q+1))).trans (le_add_of_nonneg_right (sum_nonneg fun t _ => cutsNN p i j q t))
  have e : originalX p i j q = shortFreeX p i j q r * slowUnit p (i r) (j r) :=
    changeFree (fun _ => p.E) (fun _ => p.B) q i j (slowX p) hr (splitFree p _ _)
  rw [e]
  exact mul_le_mul u (((free_profile p.a).dec (big.trans (abs_sub_comm _ _).le)).trans
    (le_add_of_nonneg_right ((bath_profile p.sk hi).nn z))) (Real.exp_pos _).le
    ((shortNN p i j q r).trans u)

theorem chargeTwo (hi : Integrable p.K) {z : ℝ} {k r s : ℕ} (hr : r < k) (hs : k ≤ s)
    (ht : s ≤ q) (big : |z| ≤ |p.x (j (k-1)) - p.x (i k)|) :
    originalX p i j q * tariff (noiseX p) (markWeights p i j) r s ≤
      bypassX p i j q k r s * savedX p z := by
  have pK := bath_profile p.sk hi
  have h : freeAt p r s (i s) (j s) = slowX p (i s) (j s) * slowUnit p (i s) (j s) := by
    rw [freeAt,Function.update_of_ne (by omega : s ≠ r),splitFree]
  let y := p.x (j (k-1)) - p.x (i k)
  let Q := loadX (freePair p r s) (bathAt p k) q i j
  have g : originalX p i j q = Q * (p.δ * slowUnit p (i r) (j r) *
      slowUnit p (i s) (j s)) * p.K y := by
    unfold originalX
    rw [changeFree (fun _ => p.E) (fun _ => p.B) q i j (slowX p)
      (by omega : r ≤ q) (splitFree p _ _)]
    change loadX (freeAt p r) _ q i j * _ = _
    rw [changeFree (freeAt p r) (fun _ => p.B) q i j (slowX p) ht h]
    change loadX (freePair p r s) _ q i j * _ * _ = _
    rw [changeBath (freePair p r s) (fun _ => p.B) q i j (removedX (n:=n))
      (by omega : 0 < k) (by omega) (c:=p.δ*p.K y) (by change p.δ * p.K y = 1 * _; rw [one_mul])]
    change Q * _ * _ * _ = _
    ring
  have qp : 0 ≤ Q := loadNN (pairNN p r s) (bathAtNN p k) _ _ _
  rw [g,mul_right_comm _ (p.K y),mul_assoc Q]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (twoSmears p i j r s) qp)
    ((pK.dec big).trans (le_add_of_nonneg_left (Real.exp_pos _).le))
    (pK.nn _) (bypassNN p i j q k r s)

end Marked
end
end

/-! PathCut -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {N L : ℕ} (p : Scheme n N L)

variable (i j : Trail (SiteX n)) (q : ℕ)

theorem savedNN (hi : Integrable p.K) (z : ℝ) : 0 ≤ savedX p z :=
  add_nonneg (Real.exp_pos _).le ((bath_profile p.sk hi).nn _)

theorem cutCharge (hi : Integrable p.K) {k : ℕ} (hk : k ∈ Finset.Ico 1 (q+1))
    {z : ℝ} (big : |z| ≤ |p.x (j (k-1)) - p.x (i k)|) :
    originalX p i j q * cutCost p i j k q ≤ allLoads p i j q * savedX p z := by
  have u : cutsX p i j q k ≤ allLoads p i j q :=
    (single_le_sum (f:=cutsX p i j q) (fun t _ => cutsNN p i j q t) hk).trans
      (le_add_of_nonneg_left (sum_nonneg fun t _ => shortNN p i j q t))
  apply le_trans _ (mul_le_mul_of_nonneg_right u (savedNN p hi z))
  rw [cutCost,cutsX,mul_left_comm,mul_assoc _ _ (savedX p z)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [straddle,Finset.mul_sum,Finset.sum_mul]
  exact sum_le_sum fun r hr => sum_le_sum fun s hs =>
    chargeTwo p i j q hi (mem_range.mp hr) (Finset.mem_Ico.mp hs).1
      (Nat.le_of_lt_succ (Finset.mem_Ico.mp hs).2) big

theorem ticketCut (hi : Integrable p.K) {w : ℝ} (unit : |w| ≤ 1)
    (cut : ∀ k, 0 < k → k ≤ q → |w| ≤ cutCost p i j k q) :
    |originalX p i j q * w| ≤
      allLoads p i j q * savedX p (keptX q (p.x (j q)-p.x (i 0))) := by
  have u := originalNN p i j q
  rw [abs_mul,abs_of_nonneg u]
  rcases selectLink p.x i j q with ⟨r,hr,t⟩|⟨k,hk,t⟩
  · exact (mul_le_of_le_one_right u unit).trans (chargeOne p i j q hi
      (Nat.le_of_lt_succ (mem_range.mp hr)) t)
  · obtain ⟨a,b⟩ := Finset.mem_Ico.mp hk
    exact (mul_le_mul_of_nonneg_left (cut k a (Nat.le_of_lt_succ b)) u).trans
      (cutCharge p i j q hi hk t)

def majorX (q : ℕ) (a b : SiteX n) :=
  net q a b (fun i j => allLoads p i j q) * savedX p (keptX q (p.x b-p.x a))

variable {R : Type*} [Ring R] [Algebra ℝ R]
theorem signedNetwork (hi : Integrable p.K) (c : Clock R) (A : SiteX n → SiteX n → R)
    (o : ∀ i j, c.ok (A i j))
    (cut : ∀ i j : Trail (SiteX n), ∀ k, 0 < k → k ≤ q →
      |signed c (fun r => A (i r) (j r)) q| ≤ cutCost p i j k q)
    (a b : SiteX n) :
    |coeff c A p.E p.B (c.T-c.D) q a b| ≤ majorX p q a b := by
  rw [networkCoeff,majorX,← netMul]
  apply (netAbs _ _ _ _).trans
  apply netEndpoints
  intro i j e f
  subst a b
  exact ticketCut p i j q hi (interval_unit (signed_blocks c (A:=fun r => A (i r) (j r))
    (fun r => o _ _)) q) (cut i j)

theorem coefficientMajor (D : MeshData n) (H : FineX D) (a b : SiteX n) :
    letI := lawX_prob D
    let c := posterior (sampledStation (stationaryX D H))
    |coeff c (obsOp D H) (freeMatrix D.Γ D.δ D.x) (BX D) (c.T-c.D) q a b| ≤
      majorX (schemeX D H 0) q a b := by
  have := lawX_prob D
  intro c
  exact signedNetwork (schemeX D H 0) q H.hi c (obsOp D H) (op_ok _ _ _ _ _ _)
    (fun i j k h l => (signedPosterior D H i j h l).trans (min_le_right _ _)) a b

end Marked
end
end

/-! GridCut -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

def rowCharge (D : MeshData n) (H : FineX D) (i : SiteX n) :=
  Measure.sum (fun q => atoms (fun j => D.x j - D.x i) (majorX (schemeX D H 0) q i))

theorem pathDom (D : MeshData n) (H : FineX D) (i : SiteX n) :
    letI := lawX_prob D
    let c := posterior (sampledStation (stationaryX D H))
    variation D.x (response c (obsOp D H) (freeMatrix D.Γ D.δ D.x) (BX D) (c.T-c.D)) i ≤
      rowCharge D H i := by
  have := lawX_prob D
  intro c
  have o : ∀ u v, c.ok (obsOp D H u v) := op_ok _ _ _ _ _ _
  apply atomic_order (fun _ _ e => regular_inj D.d H.m (sub_left_inj.mp e))
  intro j
  rw [response,of_apply,rowCharge,Measure.sum_apply _ (measurableSet_singleton _)]
  have t := coeff_sum (normalized_grid D.d (bath_profile D.sk H.hi) D.x o)
    (marginX D H) (L:=c.T-c.D) (Or.inr rfl) i j
  have z := norm_tsum_le_tsum_norm t.norm
  simp only [Real.norm_eq_abs] at z
  apply (ENNReal.ofReal_le_ofReal z).trans
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) t.abs]
  apply ENNReal.tsum_le_tsum
  intro q
  exact (ENNReal.ofReal_le_ofReal (coefficientMajor q D H i j)).trans
    (scalar_atom (x:=fun u => D.x u-D.x i) (w:=majorX (schemeX D H 0) q i) j)

variable {Γ : ℝ} {K : ℝ → ℝ} (g : Grid) (a : 0 < Γ) (sk : Spectral K)
  (hi : Integrable K) (l : ℕ)

def latticeData (h : ℝ) : MeshData (g.edges l) :=
  ⟨Γ, g.step l, h, K, site g l, a, g.pos l, sk⟩

def localBill (fine : eu Γ (g.step l) * bu K (g.step l) < 1) (i : SiteX (g.edges l)) :=
  rowCharge (latticeData g a sk l 0) ⟨sites g l,hi,fine⟩ i

theorem signedGrid (fine : eu Γ (g.step l) * bu K (g.step l) < 1) (h : ℝ)
    (i : SiteX (g.edges l)) :
    variation (site g l) (finiteProper g a sk h l) i ≤ localBill g a sk hi l fine i := by
  let D := latticeData g a sk l h
  let H : FineX D := ⟨sites g l,hi,fine⟩
  have := posterior_probability a (g.pos l) h sk (site g l)
  have w := (exact_discrepancy g a sk hi h l fine (stationaryX D H)).2
  have k : Marked.remainder a (g.pos l) (sites g l) h (K:=K) (stationaryX D H) = 0 :=
    zeroResidual D H
  rw [k,mul_zero,zero_mul] at w
  rw [sub_eq_zero.mp w]
  exact pathDom D H i

end Marked
end
end


#check Marked.netZero
#print axioms Marked.netZero
#check Marked.netNext
#print axioms Marked.netNext
#check Marked.netEndpoints
#print axioms Marked.netEndpoints
#check Marked.netCongr
#print axioms Marked.netCongr
#check Marked.netAbs
#print axioms Marked.netAbs
#check Marked.netMul
#print axioms Marked.netMul
#check Marked.netAdd
#print axioms Marked.netAdd
#check Marked.netSum
#print axioms Marked.netSum
#check Marked.loadNN
#print axioms Marked.loadNN
#check Marked.loadStep
#print axioms Marked.loadStep
#check Marked.frontCongr
#print axioms Marked.frontCongr
#check Marked.networkWord
#print axioms Marked.networkWord
#check Marked.networkCoeff
#print axioms Marked.networkCoeff
#check Marked.smallRecord
#print axioms Marked.smallRecord
#check Marked.selectLink
#print axioms Marked.selectLink
#check Marked.splitLoad
#print axioms Marked.splitLoad
#check Marked.singleFactor
#print axioms Marked.singleFactor
#check Marked.changeFree
#print axioms Marked.changeFree
#check Marked.changeBath
#print axioms Marked.changeBath
#check Marked.slowNN
#print axioms Marked.slowNN
#check Marked.noiseXnn
#print axioms Marked.noiseXnn
#check Marked.rerouteXnn
#print axioms Marked.rerouteXnn
#check Marked.freeAtNN
#print axioms Marked.freeAtNN
#check Marked.pairNN
#print axioms Marked.pairNN
#check Marked.bathAtNN
#print axioms Marked.bathAtNN
#check Marked.slowIdent
#print axioms Marked.slowIdent
#check Marked.slowSym
#print axioms Marked.slowSym
#check Marked.splitFree
#print axioms Marked.splitFree
#check Marked.slowMark
#print axioms Marked.slowMark
#check Marked.twoSmears
#print axioms Marked.twoSmears
#check Marked.originalNN
#print axioms Marked.originalNN
#check Marked.bypassNN
#print axioms Marked.bypassNN
#check Marked.shortNN
#print axioms Marked.shortNN
#check Marked.cutsNN
#print axioms Marked.cutsNN
#check Marked.chargeOne
#print axioms Marked.chargeOne
#check Marked.chargeTwo
#print axioms Marked.chargeTwo
#check Marked.savedNN
#print axioms Marked.savedNN
#check Marked.cutCharge
#print axioms Marked.cutCharge
#check Marked.ticketCut
#print axioms Marked.ticketCut
#check Marked.signedNetwork
#print axioms Marked.signedNetwork
#check Marked.coefficientMajor
#print axioms Marked.coefficientMajor
#check Marked.pathDom
#print axioms Marked.pathDom
#check Marked.signedGrid
#print axioms Marked.signedGrid
