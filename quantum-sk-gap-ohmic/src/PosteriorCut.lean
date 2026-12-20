module
public import PosteriorPaths


/-! Corridors -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (M B : Rung ι) (a b : ι)

def leg (s : ℕ) : ℕ → Matrix ι ι ℝ
  := Nat.rec (motive:=fun _ => Matrix ι ι ℝ) 1 (fun t X => X * M (s+t) * B (s+t+1))

theorem leg0 (s : ℕ) : leg M B s 0 = 1 := rfl
theorem legStep (s t : ℕ) :
    leg M B s (t+1) = leg M B s t * M (s+t) * B (s+t+1) := rfl

theorem legSplit (s r t : ℕ) :
    leg M B s (r+t) = leg M B s r * leg M B (s+r) t := by
  induction t with
  | zero => simp [leg0]
  | succ t ih =>
    rw [← Nat.add_assoc,legStep,legStep M B (s+r),ih]
    simp only [Nat.add_assoc,mul_assoc]

omit [DecidableEq ι] in
theorem netStep (q : ℕ) (f : Trail ι → ℝ) :
    net (q+1) a b (fun i j => loadX M B (q+1) i j * f i) =
      ∑ v, (∑ u, net q a u (fun i j => loadX M B q i j * f (Function.update i (q+1) v)) *
        B (q+1) u v) * M (q+1) v b := by
  rw [netNext,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro u _
  rw [← netMul,← netMul]
  apply netCongr
  intro i j e
  rw [loadStep,e]
  ring

theorem netPlain (q : ℕ) :
    net q a b (loadX M B q) = (leg M B 0 q * M q) a b := by
  induction q generalizing b with
  | zero => simp [leg0,netZero,loadX]
  | succ q ih =>
    simpa only [mul_one,legStep,zero_add,ih,mul_apply] using netStep M B a b q (fun _ => 1)

theorem netMark (r t : ℕ) (g : ι → ℝ) :
    net (r+t) a b (fun i j => loadX M B (r+t) i j * g (i r)) =
      (leg M B 0 r * Matrix.diagonal g * leg M B r t * M (r+t)) a b := by
  induction t generalizing b with
  | zero =>
    rw [Nat.add_zero,leg0,mul_one]
    cases r with
    | zero => simp [netZero,loadX,leg0,diagonal_mul,mul_comm]
    | succ r =>
      rw [netStep M B a b _ (fun i => g (i (r+1)))]
      simp only [Function.update_self,netMul,netPlain,legStep,zero_add]
      rw [mul_apply]
      apply sum_congr rfl
      intro v _
      rw [mul_diagonal,mul_apply,Finset.sum_mul]
      simp only [mul_right_comm _ (g v), Finset.sum_mul]
  | succ t ih =>
    rw [← Nat.add_assoc,netStep M B a b _ (fun i => g (i r)),legStep]
    simp only [Function.update_of_ne (by omega : r ≠ r+t+1),ih,← mul_assoc]
    rw [mul_apply]
    apply sum_congr rfl
    intro v _
    rw [mul_apply]

theorem netReroute (r d t : ℕ) (J : Matrix ι ι ℝ) :
    net (r+(d+1)+t) a b (fun i j => loadX M B (r+(d+1)+t) i j *
      J (i r) (i (r+(d+1)))) =
    (leg M B 0 r * (leg M B r (d+1)).hadamard J * leg M B (r+(d+1)) t *
      M (r+(d+1)+t)) a b := by
  induction t generalizing b with
  | zero =>
    rw [Nat.add_zero,leg0,mul_one,← Nat.add_assoc r d 1,
      netStep M B a b _ (fun i => J (i r) (i (r+d+1)))]
    simp only [Function.update_self,Function.update_of_ne (by omega : r ≠ r+d+1)]
    rw [mul_apply]
    apply sum_congr rfl
    intro v _
    simp_rw [netMark M B a _ r d (fun u => J u v)]
    rw [← mul_apply,legStep,mul_assoc,mul_assoc,mul_assoc,mul_apply]
    congr 1
    apply sum_congr rfl
    intro u _
    simp only [hadamard_apply,diagonal_mul,mul_assoc,mul_comm (J u v)]
  | succ t ih =>
    rw [← Nat.add_assoc, netStep M B a b _ (fun i => J (i r) (i (r+(d+1)))),legStep M B (r+(d+1)) t]
    simp only [Function.update_of_ne (by omega : r ≠ r+(d+1)+t+1),
      Function.update_of_ne (by omega : r+(d+1) ≠ r+(d+1)+t+1),ih,← mul_assoc]
    rw [mul_apply]
    apply sum_congr rfl
    intro v _
    rw [mul_apply]

end Marked
end
end

/-! Attach -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (M B : Rung ι) (E K S : Matrix ι ι ℝ)

theorem constantLeg (s t : ℕ) (a : ∀ u, s ≤ u → u < s+t → M u = E)
    (b : ∀ u, s < u → u ≤ s+t → B u = K) :
    leg M B s t = (E*K)^t := by
  induction t with
  | zero => simp [leg0]
  | succ t ih =>
    rw [legStep,ih (fun u h l => a u h (by omega)) (fun u h l => b u h (by omega)),
      a _ (by omega) (by omega),b _ (by omega) (by omega),pow_succ,mul_assoc]

theorem firstLeg (s t : ℕ) (e : M s = S) (a : ∀ u, s < u → u ≤ s+t → M u = E)
    (b : ∀ u, s < u → u ≤ s+t → B u = K) :
    leg M B s t * M (s+t) = S * (K*E)^t := by
  induction t with
  | zero => simp [leg0,e]
  | succ t ih =>
    rw [legStep,ih (fun u h l => a u h (by omega)) (fun u h l => b u h (by omega)),
      a _ (by omega) (by omega),b _ (by omega) (by omega),pow_succ]
    simp only [mul_assoc]

theorem middleLeg (s u v : ℕ) (R : Matrix ι ι ℝ) (f : M s = S)
    (m : ∀ r, s < r → r < s+(u+1+v) → M r = E)
    (k : B (s+u+1) = R) (b : ∀ r, s < r → r ≤ s+(u+1+v) → r ≠ s+u+1 → B r = K) :
    leg M B s (u+1+v) = S * (K*E)^u * R * (E*K)^v := by
  rw [legSplit,legStep,k,firstLeg M B E K S s u f
    (fun r h l => m r h (by omega)) (fun r h l => b r h (by omega) (by omega)),
    constantLeg M B E K (s+(u+1)) v
      (fun r h l => m r (by omega) (by omega)) (fun r h l => b r (by omega) (by omega) (by omega))]

theorem joinToll (r s q : ℕ) (l : r < s) (h : s ≤ q) (J : Matrix ι ι ℝ) (a b : ι) :
    net q a b (fun i j => loadX M B q i j * J (i r) (i s)) =
      (leg M B 0 r * (leg M B r (s-r)).hadamard J * (leg M B s (q-s) * M q)) a b := by
  have e := netReroute M B a b r (s-r-1) (q-s) J
  rw [show s-r-1+1 = s-r by omega, show r+(s-r) = s by omega,show s+(q-s) = q by omega,
    mul_assoc _ (leg M B s (q-s))] at e
  exact e

end Marked
end
end

/-! LegExtract -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {N L : ℕ} (p : Scheme n N L)

variable (a b : SiteX n)

def prefixX (r : ℕ) := (p.E * p.B)^r
def suffixX (t : ℕ) := slowX p * (p.B * p.E)^t
def insideX (u v : ℕ) := suffixX p u * removedX * prefixX p v

theorem extractFree (q r : ℕ) (l : r ≤ q) :
    net q a b (fun i j => shortFreeX p i j q r) =
      (prefixX p r * suffixX p (q-r)) a b := by
  change net q a b (loadX _ _ _) = _
  let M := freeAt p r
  let B : Rung (SiteX n) := fun _ => p.B
  have e : leg M B r (q-r) * M q = suffixX p (q-r) := by
    have h := firstLeg M B p.E p.B (slowX p) r (q-r) (by simp [M,freeAt])
      (fun u a _ => Function.update_of_ne a.ne' _ _) (fun _ _ _ => rfl)
    rwa [Nat.add_sub_of_le l] at h
  have h := legSplit M B 0 r (q-r)
  rw [Nat.add_sub_of_le l,zero_add,constantLeg M B p.E p.B 0 r
    (fun u _ a => Function.update_of_ne (by omega : u ≠ r) _ _) (fun _ _ _ => rfl)] at h
  rw [netPlain,h,mul_assoc,e]
  rfl

theorem extractPair (q k r s : ℕ) (hr : r < k) (hs : k ≤ s) (ht : s ≤ q) :
    net q a b (fun i j => bypassX p i j q k r s) =
      (prefixX p r * (insideX p (k-r-1) (s-k)).hadamard ((4:ℝ) • rerouteX p) *
        suffixX p (q-s)) a b := by
  let M := freePair p r s
  let B := bathAt p k
  have fm (u : ℕ) (ur : u ≠ r) (us : u ≠ s) : M u = p.E := by
    unfold M
    rw [freePair,Function.update_of_ne us,freeAt,Function.update_of_ne ur]
  have fb (u : ℕ) (uk : u ≠ k) : B u = p.B := Function.update_of_ne uk _ _
  have u : leg M B 0 r = prefixX p r :=
    constantLeg M B p.E p.B 0 r (fun z _ e => fm z (by omega) (by omega))
      (fun z _ e => fb z (by omega))
  have v : leg M B s (q-s) * M q = suffixX p (q-s) := by
    have e := firstLeg M B p.E p.B (slowX p) s (q-s) (by simp [M,freePair])
      (fun z h _ => fm z (by omega) (by omega)) (fun z h _ => fb z (by omega))
    rwa [Nat.add_sub_of_le ht] at e
  have w : leg M B r (s-r) = insideX p (k-r-1) (s-k) := by
    rw [show s-r = k-r-1+1+(s-k) by omega]
    apply middleLeg M B p.E p.B (slowX p)
    · simp [M,freePair,freeAt, show r ≠ s by omega]
    · exact fun z h l => fm z (by omega) (by omega)
    · simp [B,bathAt,show r+(k-r-1)+1 = k by omega]
    · exact fun z _ _ e => fb z (by omega)
  have e := joinToll M B r s q (by omega) ht ((4:ℝ) • rerouteX p) a b
  rw [u,v,w] at e
  exact e

end Marked
end
end

/-! MatrixCaps -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def strip (A : Matrix ι ι ℝ) (c : ℝ) := ∀ i, ∑ j, A i j ≤ c
variable {A B : Matrix ι ι ℝ} {a b : ℝ}

omit [DecidableEq ι] in
theorem stripMul (l : nn A) (r : 0 ≤ b) (x : strip A a) (y : strip B b) : strip (A*B) (a*b) := by
  intro i
  simp only [mul_apply]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (x i) r)
  rw [sum_mul]
  exact sum_le_sum fun j _ => by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (y j) (l i j)

theorem stripPow (l : nn A) (r : 0 ≤ a) (x : strip A a) (m : ℕ) : strip (A^m) (a^m) := by
  induction m with
  | zero =>
    intro i
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact stripMul (power_nn l _) r ih x

omit [DecidableEq ι] in
theorem eraseCap (x : strip A a) (y : strip Bᵀ b) (z : 0 ≤ b) (u : nn A)
    (R : Matrix ι ι ℝ) (e : ∀ i j, R i j = 1) (i j : ι) :
    (A * R * B) i j ≤ a * b := by
  rw [mul_assoc,mul_apply]
  apply le_trans _ (mul_le_mul_of_nonneg_right (x i) z)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (u i k)
  simpa [mul_apply,e] using y j

omit [DecidableEq ι] in
theorem collapseInside {C J : Matrix ι ι ℝ} {d : ℝ} (u : nn A) (v : nn B) (p : nn J)
    (e : ∀ i j, C i j ≤ d) (i j : ι) :
    (A * C.hadamard ((4:ℝ) • J) * B) i j ≤ 4*d * (A * J * B) i j := by
  have h : below (C.hadamard ((4:ℝ) • J)) ((4*d) • J) := by
    intro s t
    simp only [hadamard_apply,Matrix.smul_apply,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (e s t) (p s t)]
  have w := mat_right (mat_left u h) v i j
  rwa [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at w

end Marked
end
end

/-! Detach -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {N L : ℕ} (p : Scheme n N L)

def slowTotal := bu (free p.Γ) p.δ
def bathTotal := bu p.K p.δ
def unitTotal := eu p.Γ p.δ
def ratioX := unitTotal p * bathTotal p

theorem slowPos : 0 ≤ slowTotal p :=
  add_nonneg (integral_nonneg (free_profile p.a).nn)
    (mul_nonneg p.b.le ((free_profile p.a).nn 0))

theorem slowStrip : strip (slowX p) (slowTotal p) :=
  row_mass (free_profile p.a) p.b p.mesh

theorem termNN (t : ℕ) : nn (prefixX p t) :=
  power_nn (mat_nonneg (free_positive p) (bath_positive p)) t

theorem suffixNN (t : ℕ) : nn (suffixX p t) :=
  mat_nonneg (slowNN p) (power_nn (mat_nonneg (bath_positive p) (free_positive p)) t)

theorem backwards (hi : Integrable p.K) (v : ℕ) :
    (prefixX p v)ᵀ = (p.B*p.E)^v := by
  have k := bath_profile p.sk hi
  have e : p.Eᵀ = p.E := by
    ext i j
    simp [Scheme.E,freeMatrix,bathMatrix,free,abs_sub_comm (p.x i) (p.x j)]
  have b : p.Bᵀ = p.B := by
    ext i j
    simp only [Scheme.B,bathMatrix,transpose_apply,of_apply]
    exact congrArg (p.δ * ·) (le_antisymm (k.dec (abs_sub_comm _ _).le) (k.dec (abs_sub_comm _ _).le))
  rw [prefixX,transpose_pow,transpose_mul,b,e]

theorem detourCap (hi : Integrable p.K) (f : ratioX p < 1) (u v : ℕ) (i j : SiteX n) :
    insideX p u v i j ≤ slowTotal p * ratioX p ^ (u+v) := by
  have m := margin p.a p.b (bath_profile p.sk hi) p.mesh f
  have t : 0 ≤ ratioX p := mul_nonneg m.e0 m.b0
  have z (k : ℕ) : strip ((p.B*p.E)^k) (ratioX p ^ k) := by
    apply stripPow (mat_nonneg (bath_positive p) (free_positive p)) t
    rw [ratioX,mul_comm]
    exact stripMul (bath_positive p) m.e0 m.br m.er
  rw [pow_add,← mul_assoc]
  exact eraseCap (stripMul (slowNN p) (pow_nonneg t _) (slowStrip p) (z u))
    (by rw [backwards p hi]; exact z v) (pow_nonneg t _) (suffixNN p u) _ (fun _ _ => rfl) i j

def shortened (q r s : ℕ) :=
  prefixX p r * rerouteX p * suffixX p (q-s)

theorem savedPair (hi : Integrable p.K) (f : ratioX p < 1) (q k r s : ℕ)
    (hr : r < k) (hs : k ≤ s) (ht : s ≤ q) (a b : SiteX n) :
    net q a b (fun i j => bypassX p i j q k r s) ≤
      4 * (slowTotal p * ratioX p ^ (s-r-1)) * shortened p q r s a b := by
  rw [extractPair p a b q k r s hr hs ht,show s-r-1 = (k-r-1)+(s-k) by omega]
  exact collapseInside (termNN p r) (suffixNN p (q-s)) (rerouteXnn p)
    (detourCap p hi f _ _) a b

end Marked
end
end


#check Marked.leg0
#print axioms Marked.leg0
#check Marked.legStep
#print axioms Marked.legStep
#check Marked.legSplit
#print axioms Marked.legSplit
#check Marked.netStep
#print axioms Marked.netStep
#check Marked.netPlain
#print axioms Marked.netPlain
#check Marked.netMark
#print axioms Marked.netMark
#check Marked.netReroute
#print axioms Marked.netReroute
#check Marked.constantLeg
#print axioms Marked.constantLeg
#check Marked.firstLeg
#print axioms Marked.firstLeg
#check Marked.middleLeg
#print axioms Marked.middleLeg
#check Marked.joinToll
#print axioms Marked.joinToll
#check Marked.extractFree
#print axioms Marked.extractFree
#check Marked.extractPair
#print axioms Marked.extractPair
#check Marked.stripMul
#print axioms Marked.stripMul
#check Marked.stripPow
#print axioms Marked.stripPow
#check Marked.eraseCap
#print axioms Marked.eraseCap
#check Marked.collapseInside
#print axioms Marked.collapseInside
#check Marked.slowPos
#print axioms Marked.slowPos
#check Marked.slowStrip
#print axioms Marked.slowStrip
#check Marked.termNN
#print axioms Marked.termNN
#check Marked.suffixNN
#print axioms Marked.suffixNN
#check Marked.backwards
#print axioms Marked.backwards
#check Marked.detourCap
#print axioms Marked.detourCap
#check Marked.savedPair
#print axioms Marked.savedPair
