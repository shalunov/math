import IU4101StrictThreshold
import IU4102BandRecoding

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101Chart
open IU4101Fusion IU4102
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : IU823FO.Model.{u}} (s : Setting M)

/-- One Borel self-reduction on the original representatives, for an
arbitrary ordinal list of maps on their classes. -/
theorem simultaneous_canonization (ad : AD M.omega) :
    IU4101.Simultaneous M.omega s.P.X s.P.O s.J s.P.a :=
  (simultaneous_pair s).mp (IU4102Physical.pairRecoding s ad)

/-- The target is any set. Apply the single-map case on the very same
diagram that realizes the interval bounds for this tower. -/
theorem threshold_sufficient (ad : AD M.omega) {L C E Q b t Z : M.obj}
    (lad : ladder M.omega s.P.a L) (tw : tower M.omega s.P.a L C E Q)
    (cut : IU4101.Threshold s.P.a b t) (avoid : ¬ emb (row Q t) (el Z)) :
    IU4101.Every Q s.P.a b Z := by
  obtain ⟨_,_,geom,att,pres⟩ := original_geometry s ad lad tw
  exact IU4101.forcedFiber s.P.H s.P.hw tw lad s.trees.height geom att pres
    (simultaneous_canonization s ad) cut avoid

theorem threshold_iff (ad : AD M.omega) {L C E Q b t : M.obj}
    (lad : ladder M.omega s.P.a L) (tw : tower M.omega s.P.a L C E Q)
    (ba : le b s.P.a) (cut : IU4101.Threshold s.P.a b t) (Z : M.obj) :
    IU4101.Every Q s.P.a b Z ↔ ¬ emb (row Q t) (el Z) :=
  ⟨threshold_necessary s ad lad tw ba cut, threshold_sufficient s ad lad tw cut⟩

/-- Both printed conclusions on the fixed chart, including existence
of the least cut for every positive b at most the height. -/
theorem both_clauses (ad : AD M.omega) {L C E Q : M.obj}
    (lad : ladder M.omega s.P.a L) (tw : tower M.omega s.P.a L C E Q) :
    IU4101.Both M.omega s.P.X s.P.O s.J s.P.a Q := by
  refine ⟨?_,simultaneous_canonization s ad⟩
  intro b pb ba
  have ha := s.trees.height
  exact ⟨IU4101.thresholdExists s.P.H ha (IU4101.leOrd ha ba) pb,
    fun _ cut => threshold_iff s ad lad tw ba cut⟩

end IU4101Chart

namespace IU4101
open IU4102 IU4102.Native IU4101Chart
attribute [local instance] IU4101Fusion.instMem
universe u

/-- §4.10.1 (tf:threshold). Produce the original diagram before the
observers, target set or alternate ladder are specified. Its own tower
and every other tower at this height satisfy both clauses. -/
theorem cardinalThresholds (V : Type u) [Membership V V] :
    ZF V → ∀ w : V, omega w → AD w →
    ∀ a : V, ord a → ¬ void a → emb (el a) (el w) →
    ∃ X O J B C E Q L W T z : V,
      ladder w a L ∧ tower w a L C E Q ∧ z ∈ a ∧ void z ∧
      (∀ i n j, rel L i n j → TripleRank w a z j) ∧
      (∃ A G K U F Y p, FixedDiagram w a L C E Q W T A G K U X B F J Y p O) ∧
      Both w X O J a Q ∧
      ∀ L' : V, ladder w a L' →
        (∃ C' E' Q', tower w a L' C' E' Q') ∧
        ∀ C' E' Q', tower w a L' C' E' Q' →
          (∃ R q, IU4103.PrefixGeometry Q' a R ∧ Attained Q' R a ∧
            Presentation w X O J a Q' R q) ∧ Both w X O J a Q' := by
  intro H w hw ad a ha pa cnt
  obtain ⟨s,e⟩ := setting_exists (M := IU4101ModelInlet.ofZF H hw) H hw ad ha pa cnt
  rw [← e]
  refine ⟨s.P.X,s.P.O,s.J,s.B,s.C,s.E,s.Q,s.L,s.W,s.T,s.z,
    s.trees.ladders,s.tower,s.za,s.zero,s.allocation,s.diagram,
    both_clauses s ad s.trees.ladders s.tower,?_⟩
  intro L lad
  exact ⟨towerExists H hw s.trees.height lad,fun _ _ _ tw =>
    ⟨original_geometry s ad lad tw,both_clauses s ad lad tw⟩⟩

/-- The arbitrary-target equivalence with the fiber and both injections
spelled out, for any of the original ladders and towers. -/
theorem arbitraryMaps {V : Type u} [Membership V V] (H : ZF V)
    {w a L C E Q b : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q) (pb : ¬ void b) (ba : le b a) :
    (∃ t, Threshold a b t) ∧ ∀ t, Threshold a b t → ∀ Z : V,
      (∀ f, graph f (row Q a) (el Z) → ∃ z A, z ∈ Z ∧
        (∀ x, x ∈ A ↔ row Q a x ∧ val f x z) ∧ emb (row Q b) (el A)) ↔
      ¬ emb (row Q t) (el Z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ :=
    cardinalThresholds V H w hw ad a ha pa cnt
  exact ((all L lad).2 C E Q tw).2.1 b pb ba

end IU4101
