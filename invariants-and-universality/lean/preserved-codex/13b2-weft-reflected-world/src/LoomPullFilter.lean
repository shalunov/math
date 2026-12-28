import LoomEquations
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}
variable {T₁ π₀ Z J : V.obj} {forms : List Formula}

theorem pass_inside (M : Presentation O) (w : Setup M H A U f J b π τ d r v X Y Z forms)
    (e : Inclusion V E) {F : E.obj} (m : E.mem F (C E))
    (z : Reading.Pass E (e.j π) (e.j d) (e.j r) (e.j X) (e.j Y) (SetOf E F)) :
    ∃ I, InternalTrace e A I ∧ LocalFilter V M.carrier M.edges A I ∧
      Transport e (Stream V b I) (SetOf E F) := by
  let J₀ : Set V.obj := {i | V.mem i V.omega ∧ E.mem (e.j i) F}
  have k : Transport e J₀ (SetOf E F) := by
    refine ⟨fun _ i => i.1,?_⟩
    intro j
    constructor
    · intro u
      obtain ⟨_,l,rfl⟩ := (digit e _).mp ((E.laws.power_spec _ _).mp m _ u)
      exact ⟨_,⟨l,u⟩,rfl⟩
    rintro ⟨_,l,rfl⟩
    exact l.2
  have q := k.pass.mp z
  let I : Set V.obj := {p | ∃ i ∈ J₀, V.app b i = p}
  have a : Stream V b I = J₀ := by
    ext i
    refine ⟨?_,fun j => ⟨j.1,i,j,rfl⟩⟩
    rintro ⟨i₀,j,u,l⟩
    have r := (w.masks.carrier _ u.1).mp (q.1 _ u).2
    refine q.2.2.1 _ u _ i₀ ((w.masks.carrier _ i₀).mpr (l ▸ r))
      ((w.masks.edge _ _ u.1 i₀).mpr ?_)
    rw [←l]
    exact (graph_order M).refl _ r
  have inside (p) (h : p ∈ I) : V.mem p A := by
    obtain ⟨_,u,rfl⟩ := h
    exact (w.read.domain.2 _ u.1).1
  refine ⟨I,?_,(Reading.pass_iff w.read w.masks inside).mp (a.symm ▸ q),a.symm ▸ k⟩
  obtain ⟨D,h⟩ := E.cut (e.j A) (push F (E.env (e.j b))) (fun s =>
    ∃ i, E.mem i (s 1) ∧ E.atPair (s 2) i (s 0)) (by int16410)
  refine ⟨D,?_⟩
  intro y y₀
  rw [h,and_iff_right ((e.mem _ _).mpr y₀)]
  constructor
  · rintro ⟨j,u,l⟩
    obtain ⟨i,v,rfl⟩ := (k.2 _).mp u
    exact ⟨i,v,map_at w.read.domain ((e.graph _ _ _).mp l)⟩
  rintro ⟨i,v,rfl⟩
  exact ⟨_,v.2,(e.graph _ _ _).mpr (w.read.domain.2 _ v.1).2⟩

end IU13B2.Dyadic.InternalTree.Loom
