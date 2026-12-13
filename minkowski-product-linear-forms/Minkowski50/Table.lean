module

public import Minkowski50.Box

@[expose] public section

namespace Inhomogeneous.Cert

structure Card where
  start : ℕ
  cut : ℕ
  cap : ℕ
  maxz : ℕ
  blocks : List Block

/-- Profiles apply up to but not including the right endpoint. -/
def sufficesFor (R : Profile) (top z : ℕ) : Bool :=
  R.all (fun x => decide (x.1 < top → x.2 ≤ z))

def tilesOK (d : ℕ) (P : ℕ → Profile) (cut start : ℕ) : List Block → Bool
 | [] => decide (start = cut)
 | b::bs => decide (start = b.lo) && b.ok d P &&
    sufficesFor (P d) b.hi b.z && tilesOK d P cut b.hi bs

def Card.ok (d : ℕ) (P : ℕ → Profile) (t : Card) : Bool :=
  decide (1 < d ∧ t.start ≤ 2*H) &&
  shrinks (P d) (P (d-1)) &&
  offered (P d) (2*H) 1 &&
  (P d).all (fun x => decide (t.start ≤ x.1)) &&
  sufficesFor (P d) t.cap t.maxz &&
  tilesOK d P t.cut t.start t.blocks

lemma grad_small {x y : ℕ} (h : grad x < grad y) : x < y :=
  lt_of_not_ge (fun he => h.not_ge (grad_mono he))

lemma profile_low {R : Profile} {top z : ℕ} {c m : ℝ}
    (hs : sufficesFor R top z = true) (hc : c < grad top) (hm : unit z ≤ m) :
    Safe R c m := by
  simp only [sufficesFor,List.all_eq_true,decide_eq_true_eq] at hs
  exact ⟨(unit_nn _).trans hm,fun x hx hxc =>
    (unit_mono (hs x hx (grad_small (hxc.trans_lt hc)))).trans hm⟩

lemma tiles_sound {d cut start : ℕ} {P : ℕ → Profile} {bs : List Block} {c m : ℝ}
    (hd : 1 < d) (h : tilesOK d P cut start bs = true)
    (hc : grad start ≤ c) (he : c < grad cut) (hbr : Branch P d c m) :
    Safe (P d) c m := by
  induction bs generalizing start with
  | nil => simp only [tilesOK,decide_eq_true_eq] at h; subst start; exact (he.not_ge hc).elim
  | cons b bs ih =>
    simp only [tilesOK,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,hb⟩,hs⟩,hrest⟩ := h
    by_cases hh : c < grad b.hi
    · exact profile_low hs hh (block_sound hd hb hc hh.le hbr)
    · exact ih hrest (le_of_not_gt hh)

/-- The geometric input to the high-minimum branch is only needed on this interval. -/
def Spectrum (t : Card) (c m : ℝ) : Prop :=
  c < grad t.cap ∧ (grad t.cut ≤ c → unit t.maxz ≤ m)

lemma card_sound {d : ℕ} {P : ℕ → Profile} {t : Card} {c m : ℝ}
    (h : t.ok d P = true) (hs : Spectrum t c m)
    (he : c < 2 → 0 < m) (hbr : Branch P d c m) :
    Safe (P d) c m ∧ 0 < m := by
  simp only [Card.ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hd,hstart⟩,_⟩,ho⟩,hlow⟩,hsuf⟩,hbs⟩ := h
  have h2 : grad (2*H) = 2 := by norm_num [grad,H]
  have hx : Safe (P d) c m := by
    by_cases hh : c < grad t.start
    · have hp := he (hh.trans_le ((grad_mono hstart).trans h2.le))
      exact ⟨hp.le,fun x hv hxc => (hh.not_ge ((grad_mono (hlow x hv)).trans hxc)).elim⟩
    by_cases hc : c < grad t.cut
    · exact tiles_sound hd hbs (le_of_not_gt hh) hc hbr
    · exact profile_low hsuf hs.1 (hs.2 (le_of_not_gt hc))
  refine ⟨hx,?_⟩
  by_cases hct : c < 2
  · exact he hct
  exact (unit_pos (by decide : 0 < 1)).trans_le
    (offer_sound hx (h2.le.trans (le_of_not_gt hct)) ho)

lemma card_shrinks {d : ℕ} {P : ℕ → Profile} {t : Card} (h : t.ok d P = true) :
    shrinks (P d) (P (d-1)) = true := by
  simp only [Card.ok,Bool.and_eq_true] at h
  exact h.1.1.1.1.2

end Inhomogeneous.Cert
