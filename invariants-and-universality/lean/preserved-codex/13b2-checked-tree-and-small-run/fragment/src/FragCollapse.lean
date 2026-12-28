import FragInjective
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

variable {l : List Formula}

structure Collapse (V : ZFCModel.{0}) (H A T f : V.obj) (l : List Formula) : Prop where
  hull : Hull V H A l
  graph : Graph V A A T f

theorem generated_collapse (l : List Formula) (params : List V.obj) (c : Count V S) :
    ∃ k χ H A T f, Universe V k χ H ∧ Collapse V H A T f l ∧
      V.sub S A ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨k,χ,H,A,h,b,m,w,_⟩ := generated l params c
  obtain ⟨B,T,f,g⟩ := graph V A
  have e := g.total
  subst B
  exact ⟨_,_,_,_,_,_,h,⟨b,g⟩,m,w⟩

namespace Collapse
variable (d : Collapse V H A T f l)
include d

theorem maps : V.Map f A T ∧ V.Onto f A T := d.graph.maps
theorem injective : V.InjOn f A := d.graph.injective d.hull.ext
theorem count : Count V T :=
  ZFCModel.trans (sym_bound ⟨f,d.maps.1,d.injective,d.maps.2⟩) d.hull.count

theorem roster : ∃ g, V.Map g V.omega T ∧ V.Onto g V.omega T :=
  onto_of_small d.count ⟨_,(d.maps.1.2 _ d.hull.nat).1⟩

theorem transitive : V.isTrans T := by
  intro x hx y hy
  obtain ⟨i,m,rfl⟩ := d.maps.2 x hx
  obtain ⟨j,u,_,rfl⟩ := (d.graph.image m).mp hy
  exact (d.maps.1.2 j u).1

theorem reflects (a : V.mem x A) (b : V.mem y A) :
    V.mem (V.app f x) (V.app f y) ↔ V.mem x y := by
  rw [d.graph.image b]
  constructor
  · rintro ⟨i,m,n,e⟩
    exact d.injective _ _ m a e ▸ n
  exact fun n => ⟨x,a,n,rfl⟩

theorem preserves (φ : Formula) (s : Nat → V.obj) (a : ∀ i, V.mem (s i) A) :
    Sat V T (fun i => V.app f (s i)) φ ↔ Sat V A s φ := by
  induction φ generalizing s with
  | eq i j => exact ⟨d.injective _ _ (a i) (a j),congrArg (V.app f)⟩
  | mem i j => exact d.reflects (a i) (a j)
  | bot => exact Iff.rfl
  | imp p q ih jh => exact imp_congr (ih s a) (jh s a)
  | all p ih =>
    have w (x) (m : V.mem x A) :
        Sat V T (push (V.app f x) (fun i => V.app f (s i))) p ↔ Sat V A (push x s) p := by
      have e : push (V.app f x) (fun i => V.app f (s i)) = fun i => V.app f (push x s i) := by
        funext i
        cases i <;> rfl
      rw [e]
      apply ih
      rintro (_|i)
      · exact m
      exact a i
    constructor
    · exact fun h x m => (w x m).mp (h _ (d.maps.1.2 _ m).1)
    intro h y n
    obtain ⟨x,m,rfl⟩ := d.maps.2 _ n
    exact (w x m).mpr (h x m)

theorem elementary {φ : Formula} (b : φ ∈ l) (s : Nat → V.obj) (a : ∀ i, V.mem (s i) A) :
    Sat V T (fun i => V.app f (s i)) φ ↔ Sat V H s φ :=
  (d.preserves φ s a).trans (d.hull.agreement _ b s a)

end Collapse

end IU13B2.Dyadic.Fragment
