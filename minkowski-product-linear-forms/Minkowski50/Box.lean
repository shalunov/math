module

public import Minkowski50.Endpoint

@[expose] public section

open Real
namespace Inhomogeneous.Cert

abbrev Profile := List (ℕ × ℕ)

def Safe (p : Profile) (c m : ℝ) : Prop :=
  0 ≤ m ∧ ∀ x ∈ p, grad x.1 ≤ c → unit x.2 ≤ m

def offered (p : Profile) (a z : ℕ) : Bool :=
  decide (z = 0) || p.any (fun x => decide (x.1 ≤ a ∧ z ≤ x.2))

lemma offer_sound {p : Profile} {c m : ℝ} {a z : ℕ} (h : Safe p c m)
    (ha : grad a ≤ c) (hx : offered p a z = true) : unit z ≤ m := by
  simp only [offered, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hx
  rcases hx with rfl | ⟨v,hv,hva,hz⟩
  · simpa [unit] using h.1
  · exact (unit_mono hz).trans (h.2 v hv ((grad_mono hva).trans ha))

def shrinks (p q : Profile) : Bool := p.all (fun x => offered q x.1 x.2)

lemma shrink_sound {p q : Profile} {c m : ℝ} (h : shrinks p q = true)
    (hq : Safe q c m) : Safe p c m := by
  simp only [shrinks,List.all_eq_true] at h
  exact ⟨hq.1,fun x hx ha => offer_sound hq ha (h x hx)⟩

structure Part where
  top : ℕ
  high : ℕ
  demand : ℕ

structure Block where
  lo : ℕ
  hi : ℕ
  z : ℕ
  loglo : ℕ
  loghi : ℕ
  low : ℕ
  child : ℕ
  parts : List Part

def Part.ok (d : ℕ) (P : ℕ → Profile) (b : Block) (p : ℕ) (a : Part) : Bool :=
  decide (p ≤ a.top ∧ a.top < d) &&
  highOK p b.hi a.high &&
  offered (P a.top) b.child a.demand &&
  ptOK d b.z b.lo b.loglo b.low a.demand &&
  ptOK d b.z b.hi b.loghi b.low a.demand &&
  ptOK d b.z b.lo b.loglo a.high a.demand &&
  ptOK d b.z b.hi b.loghi a.high a.demand

def partsOK (d : ℕ) (P : ℕ → Profile) (b : Block) (p : ℕ) : List Part → Bool
 | [] => decide (p = d)
 | a::as => a.ok d P b p && partsOK d P b (a.top+1) as

def Block.ok (d : ℕ) (P : ℕ → Profile) (b : Block) : Bool :=
  decide (0 < b.lo ∧ b.lo < b.hi) &&
  logOK b.lo b.loglo && logOK b.hi b.loghi &&
  lowOK d b.lo b.low &&
  childOK b.lo b.low b.child &&
  partsOK d P b 1 b.parts

lemma part_exists {d p r : ℕ} {P : ℕ → Profile} {b : Block} {ls : List Part}
    (h : partsOK d P b p ls = true) (hp : 0 < p) (hr : p ≤ r) (hd : r < d) :
    ∃ (k : ℕ) (a : Part), 0 < k ∧ k ≤ r ∧ r ≤ a.top ∧ a.ok d P b k = true := by
  induction ls generalizing p with
  | nil => simp only [partsOK,decide_eq_true_eq] at h; omega
  | cons a ls ih =>
    simp only [partsOK,Bool.and_eq_true] at h
    by_cases he : r ≤ a.top
    · exact ⟨p,a,hp,hr,he,h.1⟩
    · exact ih h.2 (by omega) (by omega)

/-- Formula (2), before specializing the child to a table. -/
def Branch (P : ℕ → Profile) (d : ℕ) (c m : ℝ) : Prop :=
  ∃ (r : ℕ) (t v w : ℝ), 0 < r ∧ r < d ∧ 1 ≤ t ∧ c ≤ t^(d-1) ∧ t^r ≤ c ∧
    3*c*t/4 ≤ v ∧ (∀ q, r ≤ q → q < d → Safe (P q) v w) ∧
    ((d:ℝ)+1)*m ≥ d*bound c t w

lemma block_sound {d : ℕ} {P : ℕ → Profile} {b : Block} {c m : ℝ} (hd : 1 < d)
    (hb : b.ok d P = true) (hc : grad b.lo ≤ c) (hc' : c ≤ grad b.hi)
    (hbr : Branch P d c m) : unit b.z ≤ m := by
  simp only [Block.ok,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hl,hlt⟩,hlogl⟩,hlogh⟩,hlo⟩,hch⟩,hparts⟩ := hb
  obtain ⟨r,t,v,w,hr,hrd,ht,htl,hth,hv,hw,hm⟩ := hbr
  obtain ⟨k,a,hk,hkr,hra,ha⟩ := part_exists hparts (by decide) hr hrd
  simp only [Part.ok,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨_,had⟩,hhi⟩,hoff⟩,h00⟩,h01⟩,h10⟩,h11⟩ := ha
  have htn : 0 ≤ t := by linarith
  have LL := low_sound hd htn hc htl hlo
  have HH := high_sound hk hkr ht hc' hth hhi
  have hR := offer_sound (hw _ hra had) (child_sound hc LL hv hch) hoff
  have hd' : 0 < d := by omega
  have hh := hl.trans hlt
  have h₀ := log_sound hl hlogl
  have h₁ := log_sound hh hlogh
  have hq := bound_segment LL HH
    (bound_interval (grad_pos hl) hc hc' (unit_nn b.low)
      (point_sound hd' hl h₀ h00) (point_sound hd' hh h₁ h01))
    (bound_interval (grad_pos hl) hc hc' (unit_nn a.high)
      (point_sound hd' hl h₀ h10) (point_sound hd' hh h₁ h11))
  have hr' : bound c t (unit a.demand) ≤ bound c t w := by
    unfold bound
    linarith [mul_le_mul_of_nonneg_left hR htn]
  have hD : (0:ℝ) < d := by exact_mod_cast hd'
  have hk' := (div_le_iff₀ hD).mp (hq.trans hr')
  exact (mul_le_mul_iff_right₀ (show 0 < (d:ℝ)+1 by positivity)).mp (by linarith)

end Inhomogeneous.Cert
