import IUDeckShift

/-! The horizontal twist (4.15)–(4.17) on the torus, realized by shear
commutators. No single-cell quarter-turn is used. -/
noncomputable section
open Function Filter Topology
namespace ToralAbC
namespace Twist

def blocks (n q : ℕ) := 2^(n+2) * q
def M (n q : ℕ) := 2^n * q
theorem blocks_eq (n q : ℕ) : blocks n q = 4 * M n q := by
  unfold blocks M; rw [pow_add]; ring

/-- The four stripe offsets, including the exceptional second-half odd case. -/
def offset (n q i : ℕ) : ℕ :=
  if i < 2^(n+1)*q then
    if i % 2 = 0 then 0 else ((i+1)/2) % q
  else
    if i % 2 = 0 then (i/2+1) % q else 1

private def raw (m i : ℕ) : ℕ :=
  if i < 2*m then
    if i % 2 = 0 then 0 else (i+1)/2
  else
    if i % 2 = 0 then i/2+1 else 1

private def tri : ℕ → ℤ
  | 0 => 0
  | j+1 => tri j + j + 1

private theorem tri_even (m : ℕ) : tri (2*m) = (m:ℤ) * (2*m+1) := by
  induction m with
  | zero => simp [tri]
  | succ m ih =>
    rw [Nat.mul_succ,tri,tri,ih]
    push_cast
    ring

/-- Integer primitive before resetting at the end of the fundamental block. -/
private def B (m i : ℕ) : ℤ :=
  tri (i/2) + ((i/2 - m : ℕ) : ℤ) +
    (if i % 2 = 1 ∧ 2*m ≤ i then (i/2 : ℕ) + (1:ℤ) else 0)

private theorem diff (m i : ℕ) : B m (i+1) - B m i = raw m i := by
  unfold B raw
  rcases Nat.mod_two_eq_zero_or_one i with he|ho
  · rw [show (i+1)/2 = i/2 by omega]
    split_ifs <;> omega
  · rw [show (i+1)/2 = i/2+1 by omega,tri]
    split_ifs <;> omega

private theorem end_value (m : ℕ) : B m (4*m) = (m:ℤ) * (2*m+2) := by
  unfold B
  rw [show 4*m/2 = 2*m by omega,tri_even,ite_eq_right (by omega),
    show 2*m-m = m by omega]
  ring

private theorem mod_offset (n q i : ℕ) :
    (q:ℤ) ∣ (raw (M n q) i : ℤ) - (offset n q i : ℤ) := by
  have h (j : ℕ) : (q:ℤ) ∣ (j:ℤ) - ((j%q:ℕ):ℤ) := by
    refine ⟨(j/q:ℕ),?_⟩
    have hw := congrArg (fun t : ℕ => (t:ℤ)) (Nat.mod_add_div j q)
    push_cast at hw ⊢
    linarith
  unfold raw offset
  rw [show 2^(n+1)*q = 2*M n q by unfold M; rw [pow_succ]; ring]
  split_ifs <;> first | exact h _ | simp

private theorem cyclic (n q i : ℕ) (hi : i < blocks n q) :
    (q:ℤ) ∣ (B (M n q) (((i+1) % blocks n q)) - B (M n q) i) - (offset n q i:ℤ) := by
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with h|h
  · change i + 1 = blocks n q at h
    have hz : (q:ℤ) ∣ B (M n q) (i+1) := by
      rw [h,blocks_eq,end_value]
      exact dvd_mul_of_dvd_left (by unfold M; push_cast; exact dvd_mul_left _ _) _
    rw [show (i+1)%blocks n q = 0 by rw [h,Nat.mod_self],
      show B (M n q) 0 = 0 by simp [B,tri]]
    have hh := (mod_offset n q i).sub hz
    rw [← diff] at hh
    convert hh using 1
    ring
  · rw [Nat.mod_eq_of_lt h,diff]
    exact mod_offset n q i

private theorem mod_proj (a : Angle) (d : ℤ) (j : ℕ) (x : V)
    (hd : (a.q : ℤ) ∣ d - (j:ℤ)) :
    πT (shift ((d:ℝ)/a.q) x) = πT (shift ((j:ℝ)/a.q) x) := by
  obtain ⟨z,hz⟩ := hd
  have hh := congrArg (fun t : ℤ => (t:ℝ)) hz
  push_cast at hh
  have hq : (a.q:ℝ) ≠ 0 := (Nat.cast_pos.mpr a.pos).ne'
  refine Prod.ext ?_ rfl
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨z,?_⟩
  change z • (1:ℝ) = (x.1+d/a.q) - (x.1+j/a.q)
  rw [zsmul_eq_mul,mul_one]
  field_simp
  linarith

def coarse (a : Angle) (s : Pos) (n : ℕ) {ε : ℝ} (he : 0 < ε) : Grid :=
  ⟨a,⟨blocks n a.q,Nat.mul_pos (by positivity) a.pos⟩,s,ε,he⟩

theorem realization (a : Angle) (s : Pos) (hs : 2 ≤ s.val) (n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ h : Lift, Respects a h ∧ ∀ (i₁ i₂ : ℕ) (j : ℤ) (x : V), i₂ < blocks n a.q →
      (coarse a s n he).cell (i₁ * blocks n a.q + i₂ : ℕ) j x →
      h.torus (πT x) = πT (shift ((offset n a.q i₂:ℝ)/a.q) x) := by
  let b (z : ℤ) := B (M n a.q) z.toNat
  obtain ⟨h,hc,hv⟩ := (coarse a s n he).transfers hs b
  refine ⟨h,hc,?_⟩
  intro i₁ i₂ j x hi hx
  change down h.up (πT x) = _
  rw [h.deck.covers,hv _ _ _ hx]
  apply mod_proj a
  let k := blocks n a.q
  change (a.q:ℤ) ∣ (b ((((i₁*k+i₂:ℕ):ℤ)+1)%(k:ℤ)) - b (((i₁*k+i₂:ℕ):ℤ)%(k:ℤ))) -
    (offset n a.q i₂:ℤ)
  have h₁ : ((i₁*k+i₂:ℕ):ℤ) % (k:ℤ) = (i₂:ℤ) := by
    push_cast
    rw [add_comm,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi)]
  have h₂ : (((i₁*k+i₂:ℕ):ℤ)+1) % (k:ℤ) = (((i₂+1)%k:ℕ):ℤ) := by
    push_cast
    rw [add_assoc,add_comm,Int.add_mul_emod_self_right]
  rw [h₁,h₂]
  simp only [b,Int.toNat_natCast]
  exact cyclic n a.q i₂ hi

def index (n q c i₁ i₂ i₃ : ℕ) := i₁ * (blocks n q * c) + i₂ * c + i₃

/-- The inner kernel of (4.29), written after multiplying both inequalities by
their (positive) denominators. -/
def kernel (n : ℕ) (a : Angle) (s c : Pos) (ε : ℝ) (i₁ i₂ i₃ j : ℕ) (x : V) :=
  Core ε (index n a.q c.val i₁ i₂ i₃)
    (((blocks n a.q:ℝ) * c.val * a.q) * x.1) ∧
  Core ε j ((s.val:ℝ) * x.2)

theorem kernel_inclusion {n : ℕ} {a : Angle} {s c : Pos} {ε : ℝ} (he : 0 < ε)
    {i₁ i₂ i₃ j : ℕ} {x : V} (hi : i₃ < c.val) (hx : kernel n a s c ε i₁ i₂ i₃ j x) :
    (coarse a s n (div_pos he (Nat.cast_pos.mpr c.property))).cell
      (i₁ * blocks n a.q + i₂ : ℕ) j x := by
  have hc : (0:ℝ) < c.val := Nat.cast_pos.mpr c.property
  have hc1 : (1:ℝ) ≤ c.val := by exact_mod_cast c.property
  have h₃ : (i₃:ℝ)+1 ≤ c.val := by exact_mod_cast hi
  have h₀ : 0 ≤ (i₃:ℝ) := Nat.cast_nonneg _
  have hd : ε / (c.val:ℝ) ≤ ε := div_le_self he.le hc1
  change Core (ε / c.val) (i₁ * blocks n a.q + i₂ : ℕ)
      (((blocks n a.q:ℝ) * a.q) * x.1) ∧ Core (ε/c.val) j ((s.val:ℝ) * x.2)
  unfold kernel Core index at hx
  unfold Core
  push_cast at hx ⊢
  refine ⟨⟨?_,?_⟩,by constructor <;> linarith [hx.2.1,hx.2.2]⟩
  · rw [← le_sub_iff_add_le',div_le_iff₀ hc]
    linarith [hx.1.1]
  · rw [le_sub_comm,div_le_iff₀ hc]
    linarith [hx.1.2]

theorem horizontal_twist (a : Angle) (s c : Pos) (hs : 2 ≤ s.val) (n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ h : Lift, Respects a h ∧ ∀ (i₁ i₂ i₃ j : ℕ) (x : V),
      i₂ < blocks n a.q → i₃ < c.val → kernel n a s c ε i₁ i₂ i₃ j x →
      h.torus (πT x) = πT (shift ((offset n a.q i₂:ℝ)/a.q) x) := by
  obtain ⟨h,hc,hx⟩ := realization a s hs n (div_pos he (Nat.cast_pos.mpr c.property))
  exact ⟨h,hc,fun i₁ i₂ _ j x hi hj hK => hx i₁ i₂ j x hi (kernel_inclusion he hj hK)⟩

end Twist
end ToralAbC
