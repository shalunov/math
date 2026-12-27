import IU4102UnionRoster
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def InclBefore (B E i x y : V) : Prop :=
  ∀ k, k ∈ i → IncludedAt B E k x y

/-- d is the successor of b. The last occupied physical rank is j.
An inclusion in the source survives at every preceding physical rank
and is reflected at the last one. -/
structure DirectedPlacement (C E X B R u d b j f : V) : Prop where
  map : graph f (row C d) (el X)
  early : ∀ x y D U, val f x D → val f y U → meet R u D U
  final : ∀ x y D U, val f x D → val f y U → (hit E b x y ↔ IncludedAt B E j D U)
  below : ∀ x y D U, val f x D → val f y U → hit E b x y → InclBefore B E j D U

theorem FixedDiagram.directedStart (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u z d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ua : u ∈ a) (zz : void z) (one : succ z d) (da : le d a) :
    ∃ f, DirectedPlacement C E X B R u d z u f := by
  have za : le z a := .inl (subOfLe ha da z (succMem one))
  have ty (x : V) (cx : row C d x) := (successorDiagramRow H tw da one x).mp cx
  have reals (x : V) (cx : row C d x) : RealRoster w x :=
    retype (ty x cx) fun _ _ v => (zeroCode tw za zz).mp (typed (ty x cx) v).2
  obtain ⟨D₀,J₀,d₀,ev,good⟩ := h.toFixedBank.goodPoint H hw ha lad tw
  obtain ⟨m,gm,em⟩ := firstFreeMap H hw lad h.spaced h.words ua h.raw d₀ (rowSet tw.1 da) reals
  have test (x y D U : V) (xd : val m x D) (yu : val m y U) :
      meet R u D U ∧ (hit E z x y ↔ IncludedAt B E u D U) := by
    obtain ⟨cx,S,sx,ds⟩ := (em x D).mp xd
    obtain ⟨cy,T,ty',ut⟩ := (em y U).mp yu
    obtain ⟨early,J,J',f,g,dj,uj,jf,jg,l,_⟩ := h.firstFreePair H hw ha lad tw ua ev good
      (reals x cx) (reals y cy) (typed gm xd).2 (typed gm yu).2 sx ty' ds ut
    exact ⟨early,(realRosterHit H tw za zz (ty x cx)).trans
      (l.symm.trans (h.toFixedBank.includedRead dj uj jf jg).symm)⟩
  refine ⟨m,gm,fun x y D U v l => (test x y D U v l).1,fun x y D U v l =>
    (test x y D U v l).2,?_⟩
  intro x y D U v l _ k ku
  exact ((h.inclusionComparison (ha.1 u ua k ku) (typed gm v).2 (typed gm l).2).mp
    ((test x y D U v l).1 k ku)).1

theorem FixedDiagram.directedLower (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u d b j v f : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (tw : tower w a L C E Q)
    (da : le d a) (bd : succ b d) (jv : succ j v) (va : le v a)
    (dp : DirectedPlacement C E X B R u d b j f) :
    RelativePlacing X R C E u v d := by
  refine ⟨f,dp.map,?_⟩
  intro x y D U xd yu
  have dx := (typed dp.map xd).2
  have ux := (typed dp.map yu).2
  have eq := successorRosterKernel H tw da bd
    ((successorDiagramRow H tw da bd x).mp (typed dp.map xd).1)
    ((successorDiagramRow H tw da bd y).mp (typed dp.map yu).1)
  refine ⟨dp.early x y D U xd yu,eq.trans ⟨?_,?_⟩⟩
  · rintro ⟨l,r⟩ k kv
    refine (h.inclusionComparison (subOfLe ha va k kv) dx ux).mpr ?_
    rcases (jv k).mp kv with kj|rfl
    · exact ⟨dp.below x y D U xd yu l k kj,dp.below y x U D yu xd r k kj⟩
    · exact ⟨(dp.final x y D U xd yu).mp l,(dp.final y x U D yu xd).mp r⟩
  · intro m
    have lr := (h.inclusionComparison (subOfLe ha va j (succMem jv)) dx ux).mp (m j (succMem jv))
    exact ⟨(dp.final x y D U xd yu).mpr lr.1,(dp.final y x U D yu xd).mpr lr.2⟩

end IU4102.Native
