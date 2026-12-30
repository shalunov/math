import IU13BNativeRule5CriticalBounds
import IU13BWStrong

/-! Critical-point inaccessibility for the original Rule 5 witness.
One elementary map with source at δ + 1 suffices. All ordered pairs
used in the graph argument already lie below δ. -/
set_option autoImplicit false
set_option warningAsError true

namespace IU13B1.RankClock
open IU16410 IU16410.ZFCModel IU13B1.Large
universe u
variable {V : ZFCModel.{u}} {δ W κ H : V.obj}

namespace Critical

private theorem pair_in_next {a b x y : V.obj} (w : levels V δ W)
    (bd : V.mem b (V.succ δ)) (ab : V.mem a b)
    (hx : V.mem x (V.app W a)) (hy : V.mem y (V.app W a)) :
    V.mem (V.pair x y) (V.app W b) := by
  refine (w.2 b bd _).mpr ⟨a,ab,?_⟩
  intro z hz
  rcases (V.laws.pair_spec _ _ _).mp hz with rfl|rfl
  · exact hx
  · exact hy

/-- Graphs on elements of the κ-th level with values in κ are subsets
of the δ-th level. The extra level strictly between κ and δ supplies
the inner pair of each Kuratowski pair. -/
theorem graph_sub {l A f : V.obj} (w : levels V δ W) (o : V.Ordinal δ)
    (ld : V.mem l δ) (kl : V.mem κ l)
    (slots : V.sub A (V.app W κ)) (m : V.Map f A κ) :
    V.sub f (V.app W δ) := by
  intro t ht
  obtain ⟨x,xa,rfl⟩ := m.1 _ ht
  have hx := slots _ xa
  have hy := w.ordinals o (below_top (o.1 _ ld _ kl)) _ (m.2 _ xa).1
  exact pair_in_next w (at_top _ _) ld
    (pair_in_next w (below_top ld) kl hx hx)
    (pair_in_next w (below_top ld) kl hx hy)

end Critical

/-- The very critical cardinal selected by signed strongness is
inaccessible. This uses no closure assumption on a moving β. -/
theorem native_rule5_strongbelow_critical
    (ha : Inaccessible V δ) (w : levels V δ W)
    (kδ : V.mem κ δ) (card : V.Card κ) (ωκ : V.mem V.omega κ)
    (strong : StrongBelow V δ H κ) : Inaccessible V κ := by
  obtain ⟨l,ld,kl⟩ := larger ⟨ha.1,.inr ha.2.1⟩ kδ
  have o := next_ordinal ha.1.1
  obtain ⟨R,N,j,r,tn,e,_,kx,fix,jump,_,_⟩ := strong l kl ld _ o (at_top _ _)
  have tx := r.trans o (at_top _ _)
  have move := e.map_trans tn kx card.1.1 _ jump _ kl
  have low := w.ordinals ha.1.1 (below_top kδ)
  have bound (A : V.obj) (slots : V.sub A (V.app W κ))
      (ax : V.mem A (V.app R (V.succ δ)))
      (back : ∀ i, V.mem i (V.app j A) → V.mem i A ∧ V.app j i = i)
      (f : V.obj) (m : V.Map f A κ) :
      ∃ b, V.mem b κ ∧ ∀ i, V.mem i A → V.mem (V.app f i) b :=
    Critical.bound e tx tn kx ax m
      (r.lift_subset w o (at_top _ _) (Critical.graph_sub w ha.1.1 ld kl slots m))
      fix move back
  refine ⟨card,ωκ,(regular_from_bounds card.1 ?_).2,?_⟩
  · intro a ak
    refine bound a (fun _ ia => low _ (card.1.1 _ ak _ ia)) (tx _ kx _ ak) ?_
    intro i ij
    rw [fix _ ak] at ij
    exact ⟨ij,fix _ (card.1.1 _ ak _ ij)⟩
  · intro b bk
    have slots : V.sub (V.power b) (V.app W κ) := by
      intro i ip
      refine (w.2 κ (below_top kδ) i).mpr ⟨b,bk,?_⟩
      intro z zi
      exact w.ordinals ha.1.1 (below_top (ha.1.1.1 _ kδ _ bk)) _
        ((V.laws.power_spec _ _).mp ip _ zi)
    have px : V.mem (V.power b) (V.app R (V.succ δ)) :=
      r.lift_subset w o (at_top _ _)
        (fun _ ip => w.mono ha.1.1 (at_top _ _) kδ _ (slots _ ip))
    exact Critical.small_of_bounds ⟨card,.inr ωκ⟩
      (bound _ slots px (Critical.power_back e tx tn kx card.1.1 fix bk px))

end IU13B1.RankClock
