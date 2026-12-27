import FaceWordImages1795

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

/-- The supplied compatible metric is invariant under translations.
Its value at the identity is constructed as an internal graph below. -/
structure MetricGuest (V : S.{u}) (N : Clock O) (g : Raw.{u}) (δ Z : S.{u}) : Prop
    extends AdditiveGuest V g where
  metric : Compatible V N (g.indexed g.X g.X) δ Z
  translate : ∀ {x y z}, g.times x y z → ∀ r,
    pairSet (pairSet g.e y) r ∈ δ → pairSet (pairSet x z) r ∈ δ

def small (ν Z x q : S.{u}) := ∃ r ∈ Z, pairSet x r ∈ ν ∧ q ∈ r

structure Gauge (V : S.{u}) (g : Raw.{u}) (δ Z ν : S.{u}) : Prop where
  internal : ν ∈ V
  graph : Graph g.X Z ν (fun x r => pairSet (pairSet g.e x) r ∈ δ)

theorem makeGauge (c : Frame V m) (s : MetricGuest V N g δ Z) :
    ∃ ν, Gauge V g δ Z ν := by
  have d : Relation c (fun x r => pairSet (pairSet g.e x) r ∈ δ) :=
    fun u v => (con c s.metric.distance).edge
      ((con c (c.down s.sound.carrier s.sound.unit)).pair u) v
  obtain ⟨_,_,sq,fn⟩ := s.metric.fn
  have total : MapsTo g.X Z (fun x r => pairSet (pairSet g.e x) r ∈ δ) :=
    fun _ h => fn.2 _ ((prodPair sq).mpr ⟨s.sound.unit,h⟩)
  obtain ⟨ν,u,f⟩ := d.graph s.sound.carrier s.metric.values total
  exact ⟨ν,u,f⟩

namespace Gauge
variable (wgt : Gauge V g δ Z ν) (s : MetricGuest V N g δ Z)
include wgt

theorem lt_iff (hx : x ∈ g.X) :
    small ν Z x b ↔ below δ Z g.e x b := by
  exact ⟨fun ⟨_,hr,e,u⟩ => ⟨_,hr,(wgt.graph.2 _ hx _ hr).mp e,u⟩,
    fun ⟨_,hr,e,u⟩ => ⟨_,hr,(wgt.graph.2 _ hx _ hr).mpr e,u⟩⟩

theorem value (e : pairSet x t ∈ ν) : small ν Z x b ↔ b ∈ t := by
  constructor
  · rintro ⟨_,_,p,u⟩
    exact (PSet.Mem.congr_right (unique wgt.graph.1 p e)).mp u
  exact fun u => ⟨_,(typed wgt.graph.1 e).2,e,u⟩

include s
theorem cut (e : pairSet x t ∈ ν) : Cut N t := by
  obtain ⟨hx,ht⟩ := typed wgt.graph.1 e
  exact s.metric.cuts _ _ _ ((wgt.graph.2 _ hx _ ht).mp e)

theorem zero (hx : x ∈ g.X) :
    g.e.Equiv x ↔ ∀ n k, 0 < n → small ν Z x (rad N n k) := by
  simp only [wgt.lt_iff hx]
  exact s.metric.zero _ s.sound.unit _ hx

theorem triangle (op : g.times x y z) {n k l j : ℕ} (hn : 0 < n) (hl : 0 < l)
    (a : small ν Z x (rad N n k)) (b : small ν Z y (rad N l j)) :
    small ν Z z (rad N (n * 2^j + l * 2^k) (k+j)) := by
  obtain ⟨hx,hy,hz⟩ := s.toAdditiveGuest.factors op
  obtain ⟨r,hr,e,u⟩ := (wgt.lt_iff hy).mp b
  exact (wgt.lt_iff hz).mpr (s.metric.triangle _ _ _ _ _ _ _ hn hl
    ((wgt.lt_iff hx).mp a) ⟨r,hr,s.translate op _ e,u⟩)

theorem symmetry (inv : g.inverses x y) (e : pairSet y t ∈ ν) : pairSet x t ∈ ν := by
  obtain ⟨hx,hy⟩ := typed s.sound.unary inv
  have ht := (typed wgt.graph.1 e).2
  exact (wgt.graph.2 _ hx _ ht).mpr (s.metric.symm _ _ _
    (s.translate (s.sound.invLaw inv).1 _ ((wgt.graph.2 _ hy _ ht).mp e)))

end Gauge

end IU1795.Ordinary.Images
end
