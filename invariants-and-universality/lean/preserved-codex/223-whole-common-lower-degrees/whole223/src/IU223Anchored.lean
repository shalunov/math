import IU222Printed
import F223Final

open IU16410 IU222FO IU223FO IU223FO.Slice IU223FO.Project
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}} {Y I a i : M.obj} {x : Real M}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500

/-- Apply the published finite-slice theorem to the singleton graph at
the specified base. A constant entry of the slice would give an atom.
Every remaining output therefore computes the full joined input. -/
theorem fixed_recovery (ad : AD M) (f : isMap M Y) (d : DiffuseLaw Y x) :
    AE M (fun r => Cone M (join x r) (Project.value Y x r)) := by
  obtain ⟨K,_,_,h⟩ := (IU222FO.support_of_ad M ad).1 _ (graphOne_unary f) x M.empty
  have empty : ∀ b, ¬M.mem b K := by
    intro b hb
    obtain ⟨_,_,k,v⟩ := witness (finite_countable (single_fin M M.empty))
      (typical_pair h (graphOne_diffuse d b))
    exact v (k.1 b hb)
  apply Typical.imp h
  intro t _ u
  apply u.2 _ _ (empty _)
  rw [graphOne_at,single_mem]
  rfl

/-- On a definable conull restriction every equal-output fiber admits
an internal covering list. The list may depend on the point. -/
theorem fixed_fibers (ad : AD M) (f : isMap M Y) (d : DiffuseLaw Y x) :
    ∃ P, IU821FO.Region M P ∧ AE M P ∧ ¬AE M (fun r => ¬P r) ∧
      ∀ r, P r → ∃ B : M.obj, ∀ s, P s ∧ Project.value Y x s = Project.value Y x r →
        ∃ j : N M, s = IU222FO.row M B j.v := by
  let P := fun r => Cone M (join x r) (Project.value Y x r)
  have full : AE M P := fixed_recovery ad f d
  refine ⟨P,fun r => d_cone ((RV.const x).join r) (valD Y x r),full,?_,?_⟩
  · intro no
    obtain ⟨_,h,k⟩ := (full.both no).choose
    exact k h
  intro r _
  obtain ⟨B,b,hB⟩ := lower_list (f (join x r))
  refine ⟨B,?_⟩
  rintro s ⟨⟨v,hv,le⟩,e⟩
  obtain ⟨j,hj⟩ := (hB s).mp ⟨v,hv.trans e,(join_r _ _).trans le⟩
  exact ⟨j,by rw [IU222FO.row,seq_read b j hj,view_eq]⟩

theorem light_of_ad (ad : AD M) (f : isMap M Y) (d : DiffuseLaw Y x) : light Y x := by
  obtain ⟨P,p,_,b,k⟩ := fixed_fibers ad f d
  exact ⟨P,p,b,k⟩

/-- The original positive-cone test. No change to the base x. -/
theorem fixed_positivity (ad : AD M) (f : isMap M Y) (d : DiffuseLaw Y x) :
    charged Y x (degree x) :=
  recovers_charge (fixed_recovery ad f d)

theorem no_obstructed_one (M : Model.{u}) (ad : AD M) : ¬ObstructedOne M := by
  intro bad
  obtain ⟨_,_,f,d,n⟩ := (fixed_failure_iff M ad).mp bad
  exact n (fixed_positivity ad f d)

theorem no_anchored_gap (M : Model.{u}) (ad : AD M) : Project.Whole M :=
  (fixed_test M ad).mpr (fun _ _ f d => fixed_positivity ad f d)

/-- Hold the complementary sample fixed. Recover the inserted row at
its original parameter, and also at almost every translated parameter. -/
theorem essential_site_recovery (ad : AD M) (c : CountableIn M I)
    (y : OneOutput M I Y) (hi : M.mem i I)
    (h : Positive M (extended M I) (changed M I a Y i)) :
    Typical M (erase M I i) (fun r =>
      let Z := inserted M I a Y i r
      let b := row M a i
      DiffuseLaw Z b ∧ charged Z b (degree b) ∧ light Z b ∧
      AE M (fun u => Cone M (join b u) (Output M I a Y (redraw M I r i u))) ∧
      AE M (fun u => charged Z (join b u) (degree (join b u)) ∧ recovers Z (join b u))) := by
  apply (diffuse_site ad c hi h).imp
  intro r _ d
  have f := insert_isMap y a i r
  refine ⟨d,fixed_positivity ad f d,light_of_ad ad f d,?_,?_⟩
  · apply (fixed_recovery ad f d).imp
    intro u e
    rwa [insert_value] at e
  apply (diffuse_rebased ad f d).imp
  exact fun _ k => ⟨fixed_positivity ad f k,fixed_recovery ad f k⟩

theorem essential_hit (ad : AD M) (c : CountableIn M I)
    (y : OneOutput M I Y) (hi : M.mem i I)
    (h : Positive M (extended M I) (changed M I a Y i)) :
    Project.Hit M I a Y i := by
  apply byContradiction
  intro no
  obtain ⟨r,_,v,u⟩ := witness (tail_count c (single M i))
    (typical_pair (essential_site_recovery ad c y hi h) (absent_site ad c hi no))
  obtain ⟨z,w,k⟩ := (v.2.2.2.1.both u).choose
  apply k
  rwa [insert_value]

end IU223FO.Fixed
