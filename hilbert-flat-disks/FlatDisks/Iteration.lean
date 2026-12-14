module

public import FlatDisks.Stretch

/-!
# A finite depth bound

Choose the strip parameters, rescale the finite sample of vertical lines
when entering a child, and pay for transverse losses with a decreasing
mesh credit. The resulting potential cannot keep increasing under a fixed
Lipschitz bound.
-/

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace lp ENNReal BigOperators
open MeasureTheory Set Finset
namespace FlatDisks

set_option maxHeartbeats 800000

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

section Parameters
variable {n : ℕ} {D : ℝ}

/-- Horizontal panels reset, vertical ones descend one level. -/
structure Scheme (n : ℕ) (D : ℝ) where
  m : ℕ
  e : ℝ
  C : ℝ
  γ : ℝ
  t : ℕ → Grid n
  bonus : ℕ → ℝ
  hg : 0 < γ
  stop : D^2 < m*e
  sizes : ∀ j, Sizes (t j) D e C
  paid : ∀ j, 0 ≤ bonus j ∧ bonus j ≤ e
  change : ∀ j, j < m → bonus (j+1) + γ + C/(t (j+1)).V ≤ bonus j
  reset : ∀ j, j ≤ m → bonus j + γ ≤ e/(t j).V^2
  wide : ∀ j, (t j).H ≤ (t j).W
  width : ∀ j, (t (j+1)).h / (t j).H * (t j).W = (t (j+1)).V
  fine : ∀ j, (t j).h ≤ 1/100
  thin : ∀ j k, k ≤ m → (t j).h * (1 + 64*(t k).V) ≤ 1

def spread (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => K * (spread K j)^2

theorem spread_pos {K : ℕ} (hK : 0 < K) (j : ℕ) : 0 < spread K j := by
  induction j with
  | zero => exact Nat.one_pos
  | succ j h => exact Nat.mul_pos hK (pow_pos h _)

theorem spread_mono {K : ℕ} (hK : 0 < K) : Monotone (spread K) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [spread, sq]
  have h := spread_pos hK j
  exact (Nat.le_mul_of_pos_right _ h).trans (Nat.le_mul_of_pos_left _ hK)

def meshGrid (n J K T : ℕ) [NeZero n] [NeZero J] [NeZero K] [NeZero T] (j : ℕ) :
    Grid n :=
  have hn := NeZero.pos n
  have hJ := NeZero.pos J
  have hK := NeZero.pos K
  have hT := NeZero.pos T
  have hj : 0 < spread K j := spread_pos (NeZero.pos _) j
  have hk : 0 < spread K (j+1) := spread_pos (NeZero.pos _) _
  have ht : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have ht' : (0 : ℝ) < T := by positivity
  have hp : (1 : ℝ) ≤ (n:ℝ)*64 := one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr hn) (by norm_num)
  { X := T * J * K * spread K j
    J := J
    L := n*64*spread K j*T
    M := n*64*T
    Xne := ⟨by positivity⟩
    Jne := inferInstance
    Lne := ⟨by positivity⟩
    Mne := ⟨by positivity⟩
    W := (T:ℝ) * ((J:ℝ) * ((n:ℝ)*64)) * spread K (j+1)
    H := (J:ℝ) * ((n:ℝ)*64)
    V := spread K j
    P := (n:ℝ)*64
    h := 1 / T
    hw := by positivity
    hh := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hJ) hp
    hv := Nat.one_le_cast.mpr hj
    hp := hp
    hs := by positivity
    hc := (div_le_iff₀ ht').mpr (by linarith)
    period := rfl
    cols := by rw [spread]; push_cast; ring
    rows := rfl
    xtile := by push_cast; field_simp
    ytile := by push_cast; field_simp }

theorem mesh_credit {v w e C K z : ℝ} (hv : 1 ≤ v) (hw : 1 ≤ w) (he : 0 < e)
    (hz : v ≤ z) (hk : w = K * v^2) (hC : 4 * (C + e/2) ≤ e*K) :
    (e/2)/w^2 + (e/4)/z^2 + C/w ≤ (e/2)/v^2 := by
  have hp : 0 < v := by linarith
  have hq : 0 < w := by linarith
  have h1 : (e/4)/z^2 ≤ (e/4)/v^2 := by gcongr
  have h2 : (e/2)/w^2 ≤ (e/2)/w := by gcongr; nlinarith
  have h3 : C/w + (e/2)/w ≤ (e/4)/v^2 := by
    rw [← add_div, div_le_div_iff₀ hq (sq_pos_of_pos hp),hk]
    linarith [mul_le_mul_of_nonneg_right hC (sq_nonneg v)]
  have h4 : (e/4)/v^2 + (e/4)/v^2 = (e/2)/v^2 := by ring
  linarith

theorem mesh_wide {e H v w T K : ℝ} (he : 0 < e) (hH : 1 ≤ H)
    (hv : 1 ≤ v) (hw : 1 ≤ w) (hT : 1 ≤ T)
    (hk : w = K * v^2) (hD : 4*D^2*(H+1) ≤ e*K) :
    2 * (2 * (D * (H + 1)) / (T*H*w)) * D ≤ e / v^2 := by
  have hW : 0 < T*H*w := by
    have hp : 0 < T := by linarith
    have hq : 0 < H := by linarith
    have hr : 0 < w := by linarith
    positivity
  have h1 : w ≤ T*H*w := le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le hT hH)
  have h2 : 0 < v := by linarith
  have aux : 4*D^2*(H+1) / (T*H*w) ≤ e / v^2 := by
    rw [div_le_div_iff₀ hW (sq_pos_of_pos h2)]
    exact (mul_le_mul_of_nonneg_right hD (sq_nonneg v)).trans (by
      rw [mul_assoc e,←hk]
      exact mul_le_mul_of_nonneg_left h1 he.le)
  convert aux using 1
  ring

theorem scheme_aux (n J K T m : ℕ) [NeZero n] [NeZero J] [NeZero K] [NeZero T]
    (e C : ℝ) (he : 0 < e) (hd : 1 ≤ D)
    (err : ((n:ℝ)*64)^2 * (n*(12*e)) ≤ (1/100)^2)
    (hJ : 4*D^2 ≤ e * (J*(n*64)))
    (hC : 4 * D * (D*(J*(n*64)+2) + (n*64)*D + 1) ≤ C)
    (hK : 4 * (C + e/2) ≤ e*K) (hk : 4*D^2*(J*(n*64)+1) ≤ e*K)
    (hT : 1000 * D ≤ T) (ht : 1+64*(spread K m : ℝ) ≤ T)
    (hm : D^2 < m*e) : Nonempty (Scheme n D) := by
  let u := meshGrid n J K T
  have tk := NeZero.pos K
  have tT : 1 ≤ (T:ℝ) := by linarith
  have tp : (0:ℝ) < T := by linarith
  have sp (j : ℕ) : (u j).V = (spread K j : ℝ) := rfl
  have sn (j : ℕ) : (u (j+1)).V = (K : ℝ) * (u j).V^2 := by
    rw [sp, sp, spread]; push_cast; rfl
  have sm : Monotone (fun j => (u j).V) :=
    fun _ _ h => Nat.cast_le.mpr (spread_mono tk h)
  have sw (j : ℕ) : (u j).W = (T:ℝ)*(u j).H*(u (j+1)).V := rfl
  have sh (j : ℕ) : (u j).h = 1/(T:ℝ) := rfl
  have sv (j : ℕ) : 1 ≤ (u j).V^2 := one_le_pow₀ (u j).hv
  refine ⟨{ m := m, e := e, C := C, γ := (e/4)/(u m).V^2,
            t := u, bonus := fun j => (e/2)/(u j).V^2,
            hg := div_pos (by positivity) (sq_pos_of_pos (u m).vp),
            stop := hm, sizes := ?_, paid := ?_, change := ?_, reset := ?_,
            wide := ?_, width := ?_, fine := ?_, thin := ?_ }⟩
  · intro j
    refine ⟨hd,he,err,?_,?_,?_,hC⟩
    · rw [sh,← mul_div_assoc, mul_one, div_le_div_iff₀ tp (by norm_num)]
      linarith
    · rw [sw]
      exact mesh_wide he (u j).hh (u j).hv (u (j+1)).hv tT (sn j) hk
    · have hh : 4 * D^2 ≤ e * (u j).H := hJ
      have aux := (div_le_iff₀ (u j).hH).mpr hh
      convert aux using 1; ring
  · intro j
    refine ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos (u j).vp)).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_left (sv j) he.le]
  · intro j h
    exact mesh_credit (u j).hv (u (j+1)).hv he (sm h.le) (sn j) hK
  · intro j h
    have hh : e/4 / (u m).V^2 ≤ e/4 / (u j).V^2 := by
      have := (u j).vp
      have := sm h
      gcongr
    refine (add_le_add le_rfl hh).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  · intro j
    rw [sw]
    exact (le_mul_of_one_le_left (u j).hH.le tT).trans
      (le_mul_of_one_le_right (mul_nonneg tp.le (u j).hH.le) (u (j+1)).hv)
  · intro j
    rw [sw,sh]
    have := (u j).hH
    field_simp
  · intro j
    rw [sh,div_le_div_iff₀ tp (by norm_num)]
    linarith
  · intro j k h
    rw [sh,div_mul_eq_mul_div,div_le_iff₀ tp]
    rw [← sp] at ht
    linarith [sm h]

theorem nat_for (x : ℝ) : ∃ k : ℕ, NeZero k ∧ x < k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 x)
  have hk' : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_left _ _) hk)
  exact ⟨k,⟨hk'.ne'⟩,lt_of_le_of_lt (le_max_right _ _) hk⟩

/-- Simultaneous choice of all grids; the constants below are independent
of the depth at which the nested construction is stopped. -/
theorem exists_scheme (n : ℕ) [NeZero n] (hd : 1 ≤ D) : Nonempty (Scheme n D) := by
  let P : ℝ := (n:ℝ)*64
  let e : ℝ := (1/100)^2 / (P^2 * (n*12))
  have hn := NeZero.pos n
  have hp : 0 < P := by unfold P; positivity
  have he : 0 < e := by unfold e; positivity
  obtain ⟨J, hJ, hJ'⟩ := nat_for (4*D^2/(e*P))
  let C := 4 * D * (D*(J*P+2) + P*D + 1)
  obtain ⟨K,hK,hK'⟩ := nat_for (max (4*(C+e/2)) (4*D^2*(J*P+1)) / e)
  obtain ⟨m,_,hm⟩ := nat_for (D^2/e)
  obtain ⟨T,hT,hT'⟩ := nat_for (max (1000*D) (1+64*(spread K m:ℝ)))
  have hw := (div_lt_iff₀ he).mp hK'
  rw [mul_comm (K:ℝ)] at hw
  refine scheme_aux n J K T m e C he hd ?_ ?_ le_rfl
    ((le_max_left ..).trans hw.le) ((le_max_right ..).trans hw.le)
    ((le_max_left ..).trans hT'.le) ((le_max_right ..).trans hT'.le)
    ((div_lt_iff₀ he).mp hm)
  · change P^2 * (n*(12*e)) ≤ _
    rw [←mul_assoc (n:ℝ), ←mul_assoc]
    unfold e
    rw [mul_div_cancel₀ _ (by positivity)]
  · have hh := (div_lt_iff₀ (mul_pos he hp)).mp hJ'
    rw [mul_left_comm] at hh
    exact hh.le

end Parameters

/-- Uniform sample law on the first column. -/
def originLaw : Sample where
  I := Unit
  finite := inferInstance
  inhabited := inferInstance
  x _ := 0

theorem origin_within {W : ℝ} (hw : 0 ≤ W) : originLaw.within W :=
  fun _ => ⟨le_rfl,hw⟩

def Sample.rescale (μ : Sample) (s : ℝ) : Sample where
  I := μ.I
  finite := inferInstance
  inhabited := inferInstance
  x z := s * μ.x z

theorem Sample.within_scale {μ : Sample} {s W : ℝ} (hs : 0 ≤ s)
    (hμ : μ.within W) : (μ.rescale s).within (s*W) :=
  fun z => ⟨mul_nonneg hs (hμ z).1, mul_le_mul_of_nonneg_left (hμ z).2 hs⟩

def zoom (G : Panel Y) (x y s : ℝ) : Panel Y :=
  fun a b => s⁻¹ • G (x+s*a) (y+s*b)

theorem horizontal_zoom (G : Panel Y) (x y s W : ℝ) :
    horizontal W (zoom G x y s) = ‖hor G x y (s*W)‖^2 := by
  simp only [horizontal, hor, slope, zoom, zero_add, mul_zero, add_zero,
    ←smul_sub, smul_smul, mul_inv_rev]

theorem vertical_zoom (G : Panel Y) (x y s H : ℝ) (μ : Sample) :
    vertical H (zoom G x y s) μ = transverse G x y (s*H) (μ.rescale s) := by
  simp only [vertical, transverse, ver, slope, zoom, zero_add, mul_zero, add_zero,
    ←smul_sub, smul_smul, mul_inv_rev, Sample.rescale]
  rfl

section Iteration
variable {n : ℕ} {D : ℝ}

namespace Scheme

variable (p : Scheme n D)

def sh (j : ℕ) : ℝ := (p.t j).h / (p.t p.m).W
def sv (j : ℕ) : ℝ := (p.t (j+1)).h / (p.t j).H

theorem sh_pos (j : ℕ) : 0 < p.sh j := div_pos (p.t j).hs (p.t p.m).hw

theorem sv_pos (j : ℕ) : 0 < p.sv j := div_pos (p.t (j+1)).hs (p.t j).hH

theorem sh_width (j : ℕ) : p.sh j * (p.t p.m).W = (p.t j).h :=
  div_mul_cancel₀ _ (p.t p.m).hw.ne'

theorem sv_height (j : ℕ) : p.sv j * (p.t j).H = (p.t (j+1)).h :=
  div_mul_cancel₀ _ (p.t j).hH.ne'

theorem sh_height (j : ℕ) : p.sh j * (p.t p.m).H ≤ 1 :=
  (mul_le_mul_of_nonneg_left (p.wide p.m) (p.sh_pos j).le).trans
    ((p.sh_width j).le.trans (p.t j).hc)

theorem sh_le (j : ℕ) : p.sh j ≤ (p.t j).h :=
  (le_mul_of_one_le_right (p.sh_pos j).le
    ((p.t p.m).hh.trans (p.wide p.m))).trans (p.sh_width j).le

theorem sv_le (j : ℕ) : p.sv j ≤ (p.t (j+1)).h :=
  (le_mul_of_one_le_right (p.sv_pos j).le (p.t j).hh).trans (p.sv_height j).le

/-- The induction invariant couples the inherited vertical energy to a
depth-dependent deficit in horizontal energy. -/
def Bound (j d : ℕ) (F : Panel Y) (μ : Sample) : Prop :=
  ((p.m:ℝ) - j)*p.e ≤ vertical (p.t j).H F μ →
    horizontal (p.t j).W F + p.bonus j ≤ D^2 + p.e - d*p.γ

theorem base (j : ℕ) (F : Panel Y) (μ : Sample)
    (hF : PanelLip D (p.t j).W (p.t j).H F) : p.Bound j 0 F μ := by
  intro _
  rw [Nat.cast_zero,zero_mul,sub_zero]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _)
    (panel_hor hF (p.t j).hw (p.t j).hH.le) _) (p.paid j).2

theorem bottom (d : ℕ) (F : Panel Y) (μ : Sample)
    (hF : PanelLip D (p.t 0).W (p.t 0).H F) (hμ : μ.within (p.t 0).W) :
    p.Bound 0 d F μ := by
  intro h
  rw [Nat.cast_zero,sub_zero] at h
  exact False.elim (p.stop.not_ge (h.trans (panel_vertical hF (p.t 0).hH hμ)))

def law (j : ℕ) (μ : Sample) : Sample := (p.t (j+1)).liftLaw (μ.rescale (p.sv j))

theorem law_within (j : ℕ) {μ : Sample} (hμ : μ.within (p.t j).W) :
    (p.law j μ).within (p.t (j+1)).W := by
  apply Grid.within
  rw [←p.width j]
  exact Sample.within_scale (p.sv_pos j).le hμ

theorem step [NeZero n] (pack : NoPack Y D n) {j d : ℕ} (hj : j < p.m)
    {F : Panel Y} {g : Lifts n Y} {ν μ : Sample} (hμ : μ.within (p.t j).W)
    (data : TestData (p.t (j+1)) D F g)
    (bh : ∀ b c a i l, p.Bound p.m d
      (zoom (g b c) ((p.t (j+1)).xf i l) ((p.t (j+1)).yc a c) (p.sh (j+1))) ν)
    (bv : ∀ b c i a u, p.Bound j d
      (zoom (g b c) ((p.t (j+1)).xc i c) ((p.t (j+1)).yf a u) (p.sv j)) μ) :
    p.Bound (j+1) (d+1) F (p.law j μ) := by
  let t := p.t (j+1)
  have hμ' : (μ.rescale (p.sv j)).within t.V := by
    rw [show t.V = p.sv j * (p.t j).W from (p.width j).symm]
    exact Sample.within_scale (p.sv_pos j).le hμ
  intro h
  rw [Nat.cast_add,Nat.cast_one] at h ⊢
  rcases data.one_step (p.sizes (j+1)) pack hμ' with H | V
  · obtain ⟨a,c,b,i,l,hgain⟩ := H
    have h0 := bh b c a i l
    have h1 := h0 (by
      rw [sub_self,zero_mul]
      exact trans_nonneg ..)
    rw [horizontal_zoom,p.sh_width] at h1
    linarith only [hgain,h1,p.reset (j+1) hj,(p.paid p.m).1]
  · obtain ⟨i,c,b,a,u,hgain,vcredit⟩ := V
    have h0 := bv b c i a u
    unfold law at h
    have h1 := h0 (by
      rw [vertical_zoom,p.sv_height]
      linarith only [vcredit, h])
    rw [horizontal_zoom,show p.sv j * (p.t j).W = (p.t (j+1)).V from p.width j] at h1
    linarith only [hgain,h1,p.change j hj]

theorem exhaust : ∃ d : ℕ, ∀ (F : Panel Y) (μ : Sample), ¬p.Bound p.m d F μ := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((D^2 + p.e)/p.γ)
  refine ⟨d,fun F μ h => ?_⟩
  have hb := h (by rw [sub_self,zero_mul]; exact trans_nonneg ..)
  have hn : 0 ≤ horizontal (p.t p.m).W F := sq_nonneg _
  linarith only [hn,hb,(p.paid p.m).1,(div_lt_iff₀ p.hg).mp hd]

end Scheme
end Iteration

end FlatDisks
