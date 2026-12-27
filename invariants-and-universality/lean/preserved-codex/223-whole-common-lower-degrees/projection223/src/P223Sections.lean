import P223Fresh
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}

/-- Positive sections of the actual lower-cone lists at a finite factor.
No computation of an input by an output is used. -/
theorem begin_factor (ad : AD M) (c : CountableIn M I) (s : Factor M I a Y F) :
    Typical M I (IU223FO.Begin M I F a Y) := by
  obtain ⟨h,G,_,p⟩ := s
  have sec := sections_of_ad M ad
  have u := (section_iff sec c h.1 (diff_spec _ _ _)
    (P:=fun r => Output M I a Y r = Output M F a G r) (by unfold Output; cp223)).mp p
  apply (section_iff sec c h.1 (diff_spec _ _ _) (P:=IU223FO.Begin M I F a Y)
    (by unfold IU223FO.Begin Output; cp223)).mpr
  apply u.imp
  intro r _ z
  apply z.imp
  intro t _ l x b
  apply tpPos (tail_count c F)
  apply z.imp
  intro w _ k
  rw [Path.splice_eq (Path.filled h.1 r t),k,const_on (fun _ v => v) h.1]
  rwa [l,const_on (fun _ v => v) h.1] at b

theorem erase_factor (ad : AD M) (c : CountableIn M I)
    (s : Factor M I a W G) (f : Head M I F) (hi : M.mem i F)
    (n : ¬M.mem i G) (Y : M.obj) : Typical M I (Remove M I F i a Y W) := by
  obtain ⟨g,B,b,p⟩ := s
  have sec := sections_of_ad M ad
  have u : M.sub (erase M I i) I := fun _ h => ((erase_spec _ _ _ _).mp h).1
  have l : M.sub G (erase M I i) := fun _ h =>
    (erase_spec _ _ _ _).mpr ⟨g.1 _ h,fun e => n (e ▸ h)⟩
  have w := omitted (f.1 _ hi) (show Complement M I (single M i) (erase M I i) from diff_spec _ _ _)
  have v := (section_iff sec c u w (P:=fun r => Output M I a W r = Output M G a B r)
    (by unfold Output; cp223)).mp p
  apply (section_iff sec c u w (P:=Remove M I F i a Y W)
    (by unfold Remove Output erase single; cp223)).mpr
  apply v.imp
  intro r _ t
  have z := freeze_cone ad (finite_countable (single_fin M i)) (b _ (draw_degrees M G a r))
    (fun x k => May M I F a Y (splice M I (erase M I i) r k) x)
    (by intro e; unfold Positive erase single; cp223)
  apply (typical_pair t z).imp
  rintro k _ ⟨eq,h⟩ x hx m
  rw [eq,const_on l g.1] at hx
  exact decrease sec c f hi r k x (h x hx m)

def SliceAt (M : Model.{u}) (I J a H S₀ j r : M.obj) :=
  IU223FO.Begin M I (read M S₀ j) a (read M H j) r ∧
  (∀ i, M.mem i I → Fresh M I a (read M H j) i r) ∧
  ∀ k, M.mem k J → ∀ F, Head M I F → ∀ i, M.mem i F → ¬ M.mem i (read M S₀ k) →
    Remove M I F i a (read M H j) (read M H k) r

theorem slice_domain (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (s : Factors M I J a H S₀) :
    Typical M I (fun r => ∀ j, M.mem j J → SliceAt M I J a H S₀ j r) := by
  apply simultaneous_of_ad ad c q
  · unfold SliceAt IU223FO.Begin Fresh Known Positive X row Output; rnf
  intro j hj
  apply typical_pair (begin_factor ad c (s.2 _ hj).1)
  apply typical_pair
  · apply simultaneous_of_ad ad c c
    · unfold Fresh Known Positive X row Output; cp223
    exact fun i hi => avoids (sections_of_ad M ad) c (f j hj) hi a
  apply simultaneous_of_ad ad c q
  · rnf
  intro k hk
  have v := simultaneous_of_ad ad c (heads_countable c) (fun F r =>
    ∀ i, M.mem i F → ¬ M.mem i (read M S₀ k) →
      Remove M I F i a (read M H j) (read M H k) r) (by rnf)
  refine (v ?_).imp fun _ _ h _ w => h _ ((head_spec _ _ _).mpr w)
  intro F hF
  have g := (head_spec _ _ _).mp hF
  apply simultaneous_of_ad ad c (finite_countable g.2)
  · rnf
  intro i hi
  by_cases e : M.mem i (read M S₀ k)
  · exact typical_all fun _ _ u => (u e).elim
  exact (erase_factor ad c (s.2 _ hk).1 g hi e (read M H j)).imp fun _ _ t _ => t

end IU223FO.Project
