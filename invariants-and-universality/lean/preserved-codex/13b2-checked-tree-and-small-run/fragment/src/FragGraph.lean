import FragPiece
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

structure Graph (V : ZFCModel.{0}) (A B T f : V.obj) : Prop where
  good : ∀ x, V.mem x B ↔ V.mem x A ∧ ∃ y, Value V A x y
  range : ∀ y, V.mem y T ↔ ∃ x, V.mem x B ∧ Value V A x y
  rel : V.Rel B T f (Value V A)

theorem graph (V : ZFCModel.{0}) (A : V.obj) : ∃ B T f, Graph V A B T f := by
  obtain ⟨B,b⟩ := V.cut A (V.env A) (fun s => ∃ y, Value V (s 1) (s 0) y) (by
    apply D.some
    exact value_def V 2 1 0)
  change ∀ x, V.mem x B ↔ V.mem x A ∧ ∃ y, Value V A x y at b
  obtain ⟨φ,d⟩ := value_def V 2 1 0
  have test (x y) : φ.holds V.mem (push y (push x (V.env A))) ↔ Value V A x y := d _
  obtain ⟨T,t⟩ := V.laws.replacement φ (V.env A) B (by
    intro x m
    obtain ⟨l,y,h⟩ := (b _).mp m
    exact ⟨y,(test _ _).mpr h,fun _ a => unique l ((test _ _).mp a) h⟩)
  obtain ⟨f,r⟩ := V.relate B T (V.env A) (fun s => Value V (s 2) (s 0) (s 1))
    (value_def V 5 0 1)
  exact ⟨_,_,_,b,fun y => (t y).trans (exists_congr fun x => and_congr_right fun _ =>
    test x y),r⟩

theorem Graph.edge (g : Graph V A B T f) :
    V.atPair f x y ↔ V.mem x A ∧ Value V A x y := by
  constructor
  · intro h
    obtain ⟨u,v,m,n,e⟩ := g.rel.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨((g.good _).mp m).1,(g.rel.2 _ _ m n).mp h⟩
  rintro ⟨m,h⟩
  have b := (g.good _).mpr ⟨m,y,h⟩
  exact (g.rel.2 _ _ b ((g.range _).mpr ⟨_,b,h⟩)).mpr h

theorem Graph.piece (g : Graph V A B T f) : Piece V A f := by
  intro x y m n
  obtain ⟨l,w⟩ := value_children m (g.edge.mp n).2
  constructor
  · intro i a b
    obtain ⟨j,h⟩ := l i a b
    exact ⟨j,g.edge.mpr ⟨a,h⟩⟩
  intro j
  exact (w j).trans (exists_congr fun i => and_congr_right fun a => and_congr_right fun _ =>
    ⟨fun h => g.edge.mpr ⟨a,h⟩,fun h => (g.edge.mp h).2⟩)

end IU13B2.Dyadic.Fragment
