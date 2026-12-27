import OrdinaryWeight1795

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

/-- Supplied additive group on the original ordinary carrier. -/
structure AdditiveGuest (V : S.{u}) (g : Raw.{u}) : Prop where
  sound : g.Sound V
  comm : ∀ {x y z}, g.times x y z → g.times y x z

theorem AdditiveGuest.internal (s : AdditiveGuest V g) (c : Frame V m) : g.code ∈ V :=
  c.pair (c.pair s.sound.carrier (c.down s.sound.carrier s.sound.unit))
    (c.pair (c.pair s.sound.product s.sound.inverse) (c.pair s.sound.topology s.sound.modeIn))

theorem AdditiveGuest.total (s : AdditiveGuest V g) (hx : x ∈ g.X) (hy : y ∈ g.X) :
    ∃ z ∈ g.X, g.times x y z := by
  obtain ⟨_,_,sq,fn⟩ := s.sound.binary
  exact (fn.2 _ ((prodPair sq).mpr ⟨hx,hy⟩)).1

theorem AdditiveGuest.factors (s : AdditiveGuest V g) (u : g.times x y z) :
    x ∈ g.X ∧ y ∈ g.X ∧ z ∈ g.X := by
  obtain ⟨_,_,sq,fn⟩ := s.sound.binary
  obtain ⟨p,q⟩ := typed fn u
  obtain ⟨l,r⟩ := (prodPair sq).mp p
  exact ⟨l,r,q⟩

theorem AdditiveGuest.det (s : AdditiveGuest V g) (u : g.times x y z) (v : g.times x y w) :
    z.Equiv w := by
  obtain ⟨_,_,_,fn⟩ := s.sound.binary
  exact unique fn u v

/-- The map and both operations are actual internal graphs. -/
structure Hom (V : S.{u}) (g d : Raw.{u}) (E : S.{u}) : Prop where
  inside : E ∈ V
  inj : Injection g.X d.X E
  map : ∀ {x y z u v w}, g.times x y z →
    pairSet x u ∈ E → pairSet y v ∈ E → pairSet z w ∈ E → d.times u v w

/-- Continuity and inverse continuity use exactly the original opens,
with the induced topology on the image for the inverse. -/
structure TopEmbedding (V : S.{u}) (g d : Raw.{u}) (E : S.{u}) : Prop extends Hom V g d E where
  continuous : ∀ U ∈ d.opens, ∃ W ∈ g.opens, ∀ x ∈ g.X, ∀ y, pairSet x y ∈ E → (x ∈ W ↔ y ∈ U)
  inverse : ∀ W ∈ g.opens, ∃ U ∈ d.opens, ∀ x ∈ g.X, ∀ y, pairSet x y ∈ E → (x ∈ W ↔ y ∈ U)

theorem Hom.unit (q : Hom V g d E) (s : AdditiveGuest V g)
    (l : (d.indexed K β).Laws V K) : pairSet g.e d.e ∈ E := by
  obtain ⟨u,_,e⟩ := (q.inj.1.2 _ s.sound.unit).1
  have v : u.Equiv d.e := l.cancelUnit (q.map (s.sound.left _ s.sound.unit) e e e)
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) v)).mp e

theorem Hom.readOne (q : Hom V g d E) (s : AdditiveGuest V g)
    (l : (d.indexed K β).Laws V K) (r : Reads H h (d.indexed K β)) :
    H.one h x ↔ pairSet g.e x ∈ E := by
  rw [r.one]
  have e := q.unit s l
  exact ⟨fun p => (PSet.Mem.congr_left (pairSet_congr (.refl _) p)).mpr e,
    fun p => unique q.inj.1 p e⟩

theorem Hom.readMul (q : Hom V g d E) (s : AdditiveGuest V g)
    (l : (d.indexed K β).Laws V K) (r : Reads H h (d.indexed K β))
    {u v : S.{u}} (op : g.times x y z) (ex : pairSet x u ∈ E) (ey : pairSet y v ∈ E) :
    H.mul h u v w ↔ pairSet z w ∈ E := by
  rw [r.mul]
  refine ⟨fun m => ?_,fun e => q.map op ex ey e⟩
  obtain ⟨_,_,e⟩ := (q.inj.1.2 _ (s.factors op).2.2).1
  have p := l.det m (q.map op ex ey e)
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) p)).mpr e

end IU1795.Ordinary.Images
end
