module

public import Minkowski50.Table

@[expose] public section

namespace Inhomogeneous.Cert

/-- A certified candidate has rank d, shortest squared dual length c, raw
deficit m = d-12M, and the exceptional property e (an orthogonal cube). -/
abbrev Cases := ℕ → ℝ → ℝ → Prop → Prop

def Optimal (E : Cases) (d : ℕ) (a m : ℝ) : Prop :=
  ∀ c' m' e', E d c' m' e' → a ≤ c' → m ≤ m'

def Attains (E : Cases) (d : ℕ) : Prop :=
  ∀ c m e, E d c m e →
  ∃ c' m' e', E d c' m' e' ∧ c ≤ c' ∧ Optimal E d c m'

def Basic (E : Cases) (d : ℕ) : Prop :=
  ∀ c m e, E d c m e → 0 ≤ m ∧ (m ≤ 0 → e)

def Split (E : Cases) (d : ℕ) (c m : ℝ) (e : Prop) : Prop :=
  ∃ i j v w a b f g, 0 < i ∧ i < d ∧ 0 < j ∧ j < d ∧
    E i v a f ∧ E j w b g ∧ c ≤ w ∧ a+b ≤ m ∧ (m ≤ 0 → f → g → e)

/-- The last normalized quotient of the horizontal lattice supplies this child. -/
def Interior (E : Cases) (d : ℕ) (c m : ℝ) : Prop :=
  (c < 2 → 0 < m) ∧
  ∃ r t v w f, 0 < r ∧ r < d ∧ 1 ≤ t ∧ c ≤ t^(d-1) ∧ t^r ≤ c ∧
    3*c*t/4 ≤ v ∧ E r v w f ∧ ((d:ℝ)+1)*m ≥ d*bound c t w

structure Geometry (E : Cases) : Prop where
  base : ∀ c m e, E 1 c m e → c = 1 ∧ 0 ≤ m ∧ e
  compact : ∀ d, 1 < d → d ≤ 50 → Attains E d
  step : ∀ d, 1 < d → d ≤ 50 → (∀ i, 0 < i → i < d → Basic E i) →
    ∀ a c m e, E d c m e → a ≤ c → Optimal E d a m →
      Split E d c m e ∨ Interior E d c m

def Spectral (E : Cases) (T : ℕ → Card) : Prop :=
  ∀ d, 1 < d → d ≤ 50 → ∀ c m e, E d c m e → Spectrum (T d) c m

structure Register (P : ℕ → Profile) (T : ℕ → Card) : Prop where
  init : ∀ x ∈ P 1, 1 < grad x.1
  checked : ∀ d, 1 < d → d ≤ 50 → (T d).ok d P = true

variable {E : Cases} {P : ℕ → Profile} {T : ℕ → Card}
variable {d : ℕ}

def Exact (E : Cases) (P : ℕ → Profile) (d : ℕ) : Prop :=
  ∀ c m e, E d c m e → Safe (P d) c m ∧ (m ≤ 0 → e)

lemma Exact.basic (h : Exact E P d) : Basic E d :=
  fun c m e he => ⟨(h c m e he).1.1, (h c m e he).2⟩

lemma relax (hh : Register P T) {r q : ℕ} {v w : ℝ}
    (hr : 0 < r) (h : Safe (P r) v w) (hrq : r ≤ q) (hq : q ≤ 50) :
    Safe (P q) v w := by
  induction q, hrq using Nat.le_induction with
  | base => exact h
  | succ q _ ih =>
    exact shrink_sound (card_shrinks (hh.checked _ (by omega) hq)) (ih (by omega))

lemma exact_at_minimum (g : Geometry E) (s : Spectral E T) (hh : Register P T)
    (hd : 1 < d) (hd' : d ≤ 50)
    (ih : ∀ i, 0 < i → i < d → Exact E P i)
    {a c m : ℝ} {e : Prop} (he : E d c m e) (ha : a ≤ c) (hm : Optimal E d a m) :
    Safe (P d) c m ∧ (m ≤ 0 → e) := by
  have hstep := g.step d hd hd' (fun i hi hi' => (ih i hi hi').basic) a c m e he ha hm
  rcases hstep with hsplit | hint
  · obtain ⟨i,j,v,w,x,y,f,f',hi,hid,hj,hjd,hef,hef',hw,hxy,heq⟩ := hsplit
    obtain ⟨hx,hx'⟩ := (ih i hi hid) _ _ _ hef
    obtain ⟨hy,hy'⟩ := (ih j hj hjd) _ _ _ hef'
    have hxy' := add_nonneg hx.1 hy.1
    have hsafe := relax hh hj hy hjd.le hd'
    have hym : y ≤ m := by linarith only [hx.1,hxy]
    refine ⟨⟨hxy'.trans hxy,fun u hu huc => (hsafe.2 u hu (huc.trans hw)).trans hym⟩,?_⟩
    intro h
    exact heq h (hx' (by linarith only [hy.1,hxy,h])) (hy' (hym.trans h))
  · obtain ⟨helem,r,t,v,w,f,hr,hrd,ht,hl,hu,hw,hf,hineq⟩ := hint
    have hsafe := ((ih r hr hrd) _ _ _ hf).1
    have hbr : Branch P d c m := ⟨r,t,v,w,hr,hrd,ht,hl,hu,hw,
      fun q hq hqd => relax hh hr hsafe hq (hqd.le.trans hd'),hineq⟩
    obtain ⟨hu',hpos⟩ := card_sound (hh.checked d hd hd') (s _ hd hd' _ _ _ he) helem hbr
    exact ⟨hu',fun h => (hpos.not_ge h).elim⟩

theorem exact_of_geometry (g : Geometry E) (s : Spectral E T) (hh : Register P T)
    (hd : 0 < d) (hd' : d ≤ 50) : Exact E P d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 1
    · subst d
      intro c m e he
      obtain ⟨rfl,hm,hq⟩ := g.base c m e he
      exact ⟨⟨hm,fun x hx hv => ((hh.init x hx).not_ge hv).elim⟩,fun _ => hq⟩
    have hd1 : 1 < d := by omega
    have ih' : ∀ i, 0 < i → i < d → Exact E P i :=
      fun i hi hid => ih _ hid hi (hid.le.trans hd')
    have all : ∀ c m e, E d c m e → Safe (P d) c m := by
      intro c m e he
      obtain ⟨c',m',e',he',hc',hm'⟩ := g.compact d hd1 hd' _ _ _ he
      have hx := (exact_at_minimum g s hh hd1 hd' ih' he' hc' hm').1
      have hle := hm' c m e he le_rfl
      exact ⟨hx.1.trans hle,fun x hq hv => (hx.2 x hq (hv.trans hc')).trans hle⟩
    intro c m e he
    refine ⟨all c m e he,?_⟩
    intro hm
    have opt : Optimal E d c m := fun v w f hf _ => hm.trans (all v w f hf).1
    exact (exact_at_minimum g s hh hd1 hd' ih' he le_rfl opt).2 hm

end Inhomogeneous.Cert
