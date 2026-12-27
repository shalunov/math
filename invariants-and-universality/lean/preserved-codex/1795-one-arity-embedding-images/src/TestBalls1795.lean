import InternalGauge1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Images
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {P A E F D₀ Z δ ν h i k t x y z w b a f β table : S.{u}}
  {g d : Raw.{u}} {H : Hosts V} {N : Clock O}

variable (s : MetricGuest V N g δ Z) (wgt : Gauge V g δ Z ν) (q : TopEmbedding V g d E)
  (l : (d.indexed K β).Laws V K)
include s wgt q l

/-- Pull the guest open unit ball back along the inverse on the image,
then refine by an original global host basis element. -/
theorem outerBasic :
    ∃ i ∈ K, (d.indexed K β).atIndex i d.e ∧ ∀ x y, pairSet x y ∈ E →
      (d.indexed K β).atIndex i y → small ν Z x (rad N 1 0) := by
  obtain ⟨W,hw,ball⟩ := s.metric.balls _ s.sound.unit 1 0 Nat.one_pos
  have he := (ball _).mpr ⟨s.sound.unit,
    (s.metric.zero _ s.sound.unit _ s.sound.unit).mp (.refl _) _ _ Nat.one_pos⟩
  obtain ⟨U,hu,pull⟩ := q.inverse W hw
  have h := (pull _ s.sound.unit _ (q.toHom.unit s.toAdditiveGuest l)).mp he
  obtain ⟨i,hi,_,o,e,t,sub⟩ := l.globalBase _ hu _ h
  refine ⟨i,hi,⟨_,o,e,t⟩,fun x y m a => ?_⟩
  have hx := (typed q.inj.1 m).1
  have xw := (pull x hx y m).mpr (sub _ ((l.inOpen e).mp a))
  exact (wgt.lt_iff hx).mpr ((ball _).mp xw).2

/-- Continuity at the unit supplies a strictly positive radius 1/2^j.
This works for any basic open containing the host identity. -/
theorem innerBasic (a : (d.indexed K β).atIndex i d.e) :
    ∃ j : ℕ, ∀ x y, pairSet x y ∈ E → small ν Z x (rad N 1 j) →
      (d.indexed K β).atIndex i y := by
  obtain ⟨U,hu,e,t⟩ := a
  obtain ⟨W,hw,pull⟩ := q.continuous U hu
  have he := (pull _ s.sound.unit _ (q.toHom.unit s.toAdditiveGuest l)).mpr t
  obtain ⟨n,j,hn,inside⟩ := s.metric.localBase _ hw _ he
  refine ⟨j,fun x y m v => ?_⟩
  have hx := (typed q.inj.1 m).1
  obtain ⟨r,hr,edge,b⟩ := (wgt.lt_iff hx).mp v
  have less := (s.metric.cuts _ _ _ edge).upper 1 j n j hn (Nat.mul_le_mul_right _ hn) b
  exact (l.inOpen e).mpr ((pull x hx y m).mp (inside x hx ⟨r,hr,edge,less⟩))

def accepts (f h a y : S.{u}) := pairSet (pairSet h a) y ∈ f

end IU1795.Ordinary.Images
end
