/-
A second-player winning strategy yields the genuine cone bound, with
a bound computable from its base.
-/
import IU42Cover

open IUA11.Game
set_option autoImplicit false
noncomputable section
namespace IUA42

def ConeBound (h : Tape → SeqNat) : Prop :=
  ∃ d b, ComputableIn (bits d) b ∧ ∀ x, Red d x → Late fun m => h x m ≤ b m

namespace IntervalGame

theorem side_safe {h : Tape → SeqNat} {s : Strategy}
    (hs : ∀ z, follows 1 s z → (z ∈ winSet h ↔ (1 : ℕ) = 0)) (x : Tape) (t : Bool) :
    Safe h (coverPlay s x t) := by
  by_contra hn
  exact one_ne_zero ((hs _ (cover_follows s x t)).mp ⟨cover_legal _ _ _,hn⟩)

theorem side_avoids {h : Tape → SeqNat} (hd : BoundedDiff h)
    {s : Strategy} (hs : ∀ z, follows 1 s z → (z ∈ winSet h ↔ (1 : ℕ) = 0))
    {x : Tape} {t : Bool} (hy : Red (secondOut (coverPlay s x t)) x) :
    Late fun m => ∀ n ≥ m, ¬ InIV (h x m) (selection (coverPlay s x t) n) := by
  have he : Same (result (coverPlay s x t)) x := by
    rw [result,cover_first]
    exact ⟨join_red (red_refl x) hy,left_red _ _⟩
  obtain ⟨K,hK⟩ := hd he
  refine ((side_safe hs x t).and (Late.above K)).mono ?_
  intro m hm n hn hv
  exact hm.1 n hn ⟨h x m,hv,(hK m).mono (width_large hm.2)⟩

theorem bound_of_second {h : Tape → SeqNat} (hd : BoundedDiff h) (hw : wins 1 (winSet h)) :
    ConeBound h := by
  obtain ⟨s,hs⟩ := hw
  obtain ⟨b,hb⟩ := endpoint_bound s
  obtain ⟨d,hb'⟩ := sequence_code b
  obtain ⟨p,hp⟩ := (cover_map s false).table
  obtain ⟨q,hq⟩ := (cover_map s true).table
  refine ⟨join d (join p q),b,lower (left_red _ _) hb',fun x hx => ?_⟩
  have hpq := red_trans (right_red d (join p q)) hx
  have hf := side_avoids hd hs (hp x (red_trans (left_red p q) hpq) x (red_refl x))
  have ht := side_avoids hd hs (hq x (red_trans (right_red p q) hpq) x (red_refl x))
  refine (hf.and ht).mono fun m hm => ?_
  suffices hlt : h x m < (frame s x m).lo from le_trans hlt.le (hb m x)
  by_contra! hge
  obtain ⟨n,hn,t,hit⟩ := covers s x hge
  cases t
  · exact hm.1 n hn hit
  · exact hm.2 n hn hit

end IntervalGame
end IUA42
