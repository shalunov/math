module

public import Minkowski50.Cross
public import Minkowski50.ShellData
public import Minkowski50.Recurrence
public import Minkowski50.Torus

@[expose] public section

namespace Inhomogeneous.Cert
open Real Finset

def Separated {d : ℕ} (V : Finset (Euc d)) : Prop :=
  (∀ x ∈ V, 1 ≤ ‖x‖) ∧ (∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ dist x y)

def Epstein (d s : ℕ) (Z : ℝ) : Prop :=
  ∀ V : Finset (Euc d), Separated V → ∑ x ∈ V, (‖x‖^s)⁻¹ ≤ Z

def SlabBound : Prop :=
  ∀ (d s : ℕ), 22 ≤ d → d < s →
    ∀ (l h t w : ℝ), 1 ≤ l → l ≤ h → 0 ≤ t → 1 ≤ 2*t^2 → 0 ≤ w →
      Edge d s l t w → Edge d s h t w →
      ∀ V : Finset (Euc d), Separated V → (∀ x ∈ V, l ≤ ‖x‖ ∧ ‖x‖ ≤ h) →
        ∑ x ∈ V, (‖x‖^s)⁻¹ ≤ w

def TailBound : Prop :=
  ∀ (d s : ℕ), 22 ≤ d → d < s →
    ∀ (r w : ℝ), 1 ≤ r → 0 ≤ w → tailCost d s π ≤ tailValue d s r w →
      ∀ V : Finset (Euc d), Separated V → (∀ x ∈ V, r ≤ ‖x‖) →
        ∑ x ∈ V, (‖x‖^s)⁻¹ ≤ w

lemma Separated.mono {d : ℕ} {V W : Finset (Euc d)} (h : Separated V) (hs : W ⊆ V) :
    Separated W := ⟨fun x hx => h.1 x (hs hx),fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩

lemma sweep_sound (hb : SlabBound) (ht : TailBound) {d s a w : ℕ} {bs : List Arc}
    (hd : 22 ≤ d) (hs : d < s) (ha : 1 ≤ hundred a)
    (h : sweep d s a w bs = true)
    (V : Finset (Euc d)) (hV : Separated V) (hl : ∀ x ∈ V, hundred a ≤ ‖x‖) :
    ∑ x ∈ V, (‖x‖^s)⁻¹ ≤ (cost w bs:ℝ) := by
  classical
  induction bs generalizing a V with
  | nil => exact ht d s hd hs _ _ ha (Nat.cast_nonneg w) (tail_sound h) V hV hl
  | cons b bs ih =>
    simp only [sweep,Arc.ok,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hab,hc⟩,h1⟩,h2⟩,hrest⟩ := h
    have hp : hundred a ≤ hundred b.top := by unfold hundred; gcongr
    have ha' := ha.trans hp
    have hnn : 0 ≤ hundred b.center := by unfold hundred; positivity
    have hsq : 1 ≤ 2*(hundred b.center)^2 := by
      have hc' : (10000:ℝ) ≤ 2*(b.center:ℝ)^2 := by exact_mod_cast hc
      unfold hundred
      linarith
    let p := fun x : Euc d => ‖x‖ ≤ hundred b.top
    have hseg := hb d s hd hs _ _ _ _ ha hp hnn hsq (Nat.cast_nonneg b.weight)
      (edge_sound h1) (edge_sound h2) (V.filter p) (hV.mono (filter_subset _ _))
      (by intro x hx; exact ⟨hl x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    have htail := ih ha' hrest (V.filter (fun x => ¬p x)) (hV.mono (filter_subset _ _))
      (by intro x hx; exact (not_le.mp (mem_filter.mp hx).2).le)
    rw [cost,Nat.cast_add,← sum_filter_add_sum_filter_not V p]
    exact add_le_add hseg htail

structure Plan where
  m : ℕ
  z : ℕ
  lastW : ℕ
  bins : List Arc

def Plan.ok (d : ℕ) (c : Card) (p : Plan) : Bool :=
  capOK d c.cap &&
    (decide (c.cap ≤ c.cut) ||
      (waveOK d p.m p.z c.cut c.maxz (cost p.lastW p.bins) &&
        sweep d (energyPower p.m) 100 p.lastW p.bins))

def Hermite (E : Cases) : Prop :=
  ∀ d, 1 < d → d ≤ 50 → ∀ c u e, E d c u e → HermiteBound d c

def Smooth (E : Cases) : Prop :=
  ∀ d, 22 ≤ d → d ≤ 50 → ∀ c u e, E d c u e →
    ∀ (m : ℕ) (z Z : ℝ), 0 < z → 0 < c → d < energyPower m →
      (turn m:ℝ) < ratio π m z c → Epstein d (energyPower m) Z →
      Oscillatory d m Z z c u

lemma spectral_of_plan {E : Cases} {T : ℕ → Card} {p : ℕ → Plan}
    (hplan : ∀ d, 1 < d → d ≤ 50 → (p d).ok d (T d) = true)
    (hH : Hermite E) (hf : Smooth E) (ha : SlabBound) (hb : TailBound) :
    Spectral E T := by
  intro d hd hd' c u e he
  have h := hplan d hd hd'
  simp only [Plan.ok,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have hc := cap_sound h.1 (hH d hd hd' c u e he)
  refine ⟨hc,?_⟩
  intro hcut
  rcases h.2 with hno | ⟨hw,hb'⟩
  · exact (hc.not_ge ((grad_mono hno).trans hcut)).elim
  obtain ⟨hz,hc',hd22,hm,hu,hcross⟩ := wave_sound hw hcut
  have hzsum : Epstein d (energyPower (p d).m) (cost (p d).lastW (p d).bins:ℝ) := by
    intro V hV
    exact sweep_sound ha hb hd22 hm (by norm_num [hundred]) hb' V hV
      (by simpa [hundred] using hV.1)
  exact cross_barrier hc' hz.le hu hcross
    (hf d hd22 hd' c u e he _ _ _ hz hc' hm hcross.1 hzsum)

end Inhomogeneous.Cert
