import P223Independent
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

def Hit (M : Model.{u}) (I a Y i : M.obj) :=
  Positive M I (fun r => Cone M (X M a r i) (Output M I a Y r))

theorem hit_full (ad : AD M) (c : CountableIn M I) (hi : M.mem i I)
    (h : Hit M I a Y i) :
    Typical M I (fun r => Cone M (X M a r i) (Output M I a Y r)) := by
  apply (zero_one_of_ad M ad c _ (by unfold X row Output; cp223) ?_).resolve_right h
  intro r t _ _ e
  have l : degree (X M a r i) = degree (X M a t i) := jcong rfl (tail_degree (e _ hi))
  unfold Output
  rw [← lower_degree,← lower_degree,l,flip_draw e]

theorem change_full (ad : AD M) (c : CountableIn M I)
    (h : Positive M (extended M I) (changed M I a Y i)) :
    Typical M (extended M I) (changed M I a Y i) := by
  apply (zero_one_of_ad M ad (ext_countable c) _ (by unfold changed replaceRow Output row; cp223)
    ?_).resolve_right h
  intro r t _ _ e
  have l : FlipPair M I (restrict M I r) (restrict M I t) := by
    intro j hj
    rw [restrict_at hj,restrict_at hj]
    exact e j (extends_rows _ _ _ hj)
  have v : FlipPair M I (replaceRow M I i r) (replaceRow M I i t) := by
    intro j hj
    rw [replace_at hj,replace_at hj]
    apply e
    split
    · exact (ext_mem _ _ _).mpr (.inr rfl)
    exact extends_rows _ _ _ hj
  unfold changed Output
  rw [flip_draw l,flip_draw v]

def inserted (M : Model.{u}) (I a Y i r : M.obj) :=
  array M (degreeSpace M) (fun d => read M Y (pasteDegree M I a r i d))

theorem insert_at (I a Y i r : M.obj) (z : Real M) :
    read M (inserted M I a Y i r) (degree z) = read M Y (pasteDegree M I a r i (degree z)) :=
  array_read (array_spec ((V.const _).rd (d_paste (V.const _) (V.const _)
    (V.const _) (V.const _) (V.root _)))) (degree_bound _)

theorem insert_value (I a Y i r : M.obj) (z : Real M) :
    value (inserted M I a Y i r) (row M a i) z =
      Output M I a Y (redraw M I r i z) := by
  rw [value,insert_at,Output,draw_redraw]

theorem insert_isMap (y : OneOutput M I Y) (a i r : M.obj) :
    isMap M (inserted M I a Y i r) := by
  intro z
  rw [insert_at]
  exact y _ (paste_degrees _ _ _ _ _ _)

theorem redraw_twice (I r i : M.obj) (z u : Real M) :
    redraw M I (redraw M I r i z) i u = redraw M I r i u := by
  apply rows_eq (redrawn _ _ _ _ _) (redrawn _ _ _ _ _)
  intro j hj
  rw [redraw_at hj,redraw_at hj,redraw_at hj]
  split <;> rfl

theorem double_draw (ad : AD M) (c : CountableIn M I)
    (h : Positive M (extended M I) (changed M I a Y i)) :
    Typical M I (fun r => AE M (fun z =>
      Output M I a Y r ≠ Output M I a Y (redraw M I r i z))) := by
  have u := (section_iff (sections_of_ad M ad) (ext_countable c) (extends_rows _ _)
    (comp_ext _ _) (P:=changed M I a Y i) (by unfold changed replaceRow Output row; cp223)).mp
    (change_full ad c h)
  apply u.imp
  intro r hr v
  rw [ae_at I]
  apply v.imp
  intro t ht b
  unfold changed replaceRow at b
  rwa [(split_inverse (extends_rows _ _) (comp_ext _ _) hr ht).1,
    splice_at ((ext_mem M I I).mpr (.inr rfl)),ite_eq_right (fresh _ _)] at b

/-- The inserted unary graph is diffuse for almost every actual frozen
complement. This follows from full change under a second independent draw. -/
theorem diffuse_site (ad : AD M) (c : CountableIn M I) (hi : M.mem i I)
    (h : Positive M (extended M I) (changed M I a Y i)) :
    Typical M (erase M I i) (fun r =>
      DiffuseLaw (inserted M I a Y i r) (row M a i)) := by
  have j : Complement M I (single M i) (erase M I i) := diff_spec _ _ _
  have v := (section_iff (sections_of_ad M ad) c (retained j) (omitted hi j)
    (P:=fun r => AE M (fun z => Output M I a Y r ≠ Output M I a Y (redraw M I r i z)))
    (by unfold AE Output row; cp223)).mp (double_draw ad c h)
  apply v.imp
  intro r _ t d
  rw [ae_at i]
  apply byContradiction
  intro n
  have b : Positive M (single M i) (fun t =>
      value (inserted M I a Y i r) (row M a i) (row M t i) = d) := pos_iff.mpr n
  obtain ⟨u,_,e,k⟩ := Path.pos_exists (Path.pos_inter b t)
  rw [redraw_splice j] at k
  rw [insert_value] at e
  have q : AE M (fun z => value (inserted M I a Y i r) (row M a i) z ≠ d) := by
    apply k.imp
    intro z l
    rw [redraw_twice,e] at l
    rw [insert_value]
    exact Ne.symm l
  exact n ((ae_at i _).mp q)

end IU223FO.Project
