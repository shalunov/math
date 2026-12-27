import IU13BLzIntervalsCompact

/-! The ordinary real-line graph tests imply the local tests on every
compact interval [-n,n]. A single affine pullback sequence on the unit
square detects Borelness of the entire original set. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t b P A N : M.obj}

theorem at_height (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (B : Generated M L.X t b) (n : Naturals M L N)
    (hp : M.Product L.X L.X P) (sect : Sections M L.X b A) (test : Tests M L.X t b A)
    (i : M.obj) (hi : M.mem i M.omega) :
    ∃ a I Q D r d, M.mem a L.X ∧ L.add (M.app N i) a = L.z ∧
      Segment M L.X L.order a (M.app N i) I ∧ Subspace M I t r ∧
      Compact M I r ∧ Generated M I r d ∧ M.Product I I Q ∧ Part M Q A D ∧
      M.sub D Q ∧ Sections M I d D ∧ Tests M I r d D ∧
      (BorelSquare M Q r D ↔ BorelSquare M P t D) := by
  have m := (n.map.2 _ hi).1
  obtain ⟨a,y,e⟩ := l.neg _ m
  have ac := symmetric l y m e (nonnegative l n hi)
  obtain ⟨I,s⟩ := segment L a (M.app N i)
  obtain ⟨Q,p⟩ := M.cartesian I I
  obtain ⟨D,w⟩ := part (M := M) Q A
  obtain ⟨r,d,u,C⟩ := subspace (M := M) I t
  obtain ⟨q,f,g⟩ := restriction_tests l top B n sect test hi y e s p w u C
  refine ⟨a,I,Q,D,r,d,y,e,s,u,compact l top y m ac s u,C,p,w,q,f,g,
    lift_square l top y m ac s u hp p,?_⟩
  intro global
  obtain ⟨j,inc,j'⟩ := inclusion (X := L.X) u (fun _ k => ((s _).mp k).1)
  obtain ⟨W,z,k⟩ := square_pull p hp inc global
  have eq : W = D := by
    apply square_ext p z.1 q
    intro x v hx hv
    rw [k _ _ hx hv,j' _ hx,j' _ hv]
  exact eq ▸ z

theorem unit_reduction (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (B : Generated M L.X t b) :
    ∃ N I Q r d, Naturals M L N ∧ Segment M L.X L.order L.z L.o I ∧
      Subspace M I t r ∧ Compact M I r ∧ Generated M I r d ∧ M.Product I I Q ∧
      ∀ P, M.Product L.X L.X P → ∀ A, M.sub A P → Sections M L.X b A → Tests M L.X t b A →
      ∃ E, Sequence M L I Q N A E ∧
        (∀ j, M.mem j M.omega → M.sub (M.app E j) Q ∧
          Sections M I d (M.app E j) ∧ Tests M I r d (M.app E j)) ∧
        (BorelSquare M P t A ↔ ∀ j, M.mem j M.omega → BorelSquare M Q r (M.app E j)) := by
  obtain ⟨G,n⟩ := naturals l
  obtain ⟨I,u⟩ := segment L L.z L.o
  obtain ⟨r,d,v,s⟩ := subspace (M := M) I t
  obtain ⟨Q,h⟩ := M.cartesian I I
  refine ⟨G,I,Q,r,d,n,u,v,compact l top l.zero l.one (.inr l.pos) u v,s,h,?_⟩
  intro R hp' W hw sect test
  obtain ⟨E,e⟩ := affine_sequence l top n u v h W
  exact ⟨E,e,fun _ m => sequence_tests l top B n u v s e sect test m,
    affine_equivalence l top n hp' hw u v h e⟩

theorem unit_obstruction (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (B : Generated M L.X t b) (hp : M.Product L.X L.X P)
    (ha : M.sub A P) (sect : Sections M L.X b A) (test : Tests M L.X t b A)
    (bad : ¬BorelSquare M P t A) :
    ∃ I Q r d D, Segment M L.X L.order L.z L.o I ∧ Subspace M I t r ∧
      Compact M I r ∧ Generated M I r d ∧ M.Product I I Q ∧
      M.sub D Q ∧ Sections M I d D ∧ Tests M I r d D ∧ ¬BorelSquare M Q r D := by
  obtain ⟨_,I,Q,r,d,_,u,v,k,s,h,w⟩ := unit_reduction l top B
  obtain ⟨E,_,m,e⟩ := w _ hp _ ha sect test
  apply Classical.byContradiction
  intro no
  refine bad (e.mpr (fun j hj => ?_))
  obtain ⟨a,f,g⟩ := m _ hj
  exact Classical.byContradiction fun z => no ⟨I,Q,r,d,M.app E j,u,v,k,s,h,a,f,g,z⟩

end IU13B.ModelBT.Line.Intervals
