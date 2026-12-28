import LabelledNatural1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}
variable {D' : Layout Q (Tags V) V.omegaTwo}

theorem assoc_guest (s : Scalars V) (a : Alphabet V.toSets s.base L)
    (n : ¬FailsTriple V.toSets s.base s.A s.B s.e L E)
    (g : Fits V.toSets s.base s.A s.B s.e L E X o H M) : Natural s L E X o (act V H) := by
  obtain ⟨h,t⟩ := to_algebra (.inr ⟨s.z,s.ok⟩) a g
  obtain ⟨p,q,r,k,i,u,v,assoc,f,e,b,c,d,l,m⟩ := h.laws
  have w (x y z) (a : V.mem x X) (b : V.mem y X) (c : V.mem z X) :
      act V H V.empty (act V H V.empty x y) z = o := by
    rw [←t.same (t.closed a b) c,←t.same a b]
    exact Classical.byContradiction (fun e => n ⟨X,o,H,M,g,x,y,z,a,b,c,e⟩)
  exact ⟨a,h.df,h.closed,h.mem,h.eqs,p,q,r,k,i,u,v,
    ⟨f,fun _ j => e _ s.one j,fun _ _ _ x y z => ⟨b _ _ _ x y z,c _ _ _ x y z⟩,
      fun _ _ _ x y z => ⟨d _ _ _ x y z,l _ _ _ x y z,m _ _ _ x y z⟩⟩,
    w,fun _ _ _ x y z => (assoc _ _ _ z x y).symm.trans (w _ _ _ z x y)⟩

theorem reflected {S' : Derivation.Ring V} (s : Scalars V)
    (d : Derivation.Scaled S' s.base s.A s.B s.e L E μ)
    (w : ∀ x y z, V.mem x S'.space → V.mem y S'.space → V.mem z S'.space →
      V.productAt S'.M (V.productAt S'.M x y) z = S'.G.id) :
    Natural s L E S'.space S'.G.id μ := by
  have p {x y} (a : V.mem x S'.space) (b : V.mem y S'.space) := (d.agr _ _ a b).1
  have q {x y} (a : V.mem x S'.space) (b : V.mem y S'.space) := (d.agr _ _ a b).2.1
  have t {x y} (a : V.mem x S'.space) (b : V.mem y S'.space) := (d.agr _ _ a b).2.2
  have l {x y} (a : V.mem x S'.space) (b : V.mem y S'.space) := field_closed S'.table a b
  have m {x y} (a : V.mem x S'.space) (b : V.mem y S'.space) : V.mem (S'.G.prod x y) S'.space :=
    field_closed S'.G.binary a b
  refine ⟨d.alphabet,d.df,d.closed,S'.G.unit_mem,d.eqs,?_,?_,?_,?_,?_,?_,?_,d.laws,?_,?_⟩
  · intro x y z a b c
    rw [q a b,q b c,q (m a b) c,q a (m b c)]
    exact S'.G.assoc x y z a b c
  · intro x y a b
    rw [q a b,q b a]
    exact S'.comm _ _ a b
  · intro x a
    rw [q a S'.G.unit_mem]
    exact (S'.G.unit_law _ a).2
  · exact fun _ _ a b => (t a b).trans (t a a).symm
  · intro x a
    rw [t a a,q a (S'.G.unary.2 _ a).1]
    exact (S'.G.inv_law _ a).2
  · intro x y z a b c
    rw [q b c,p a (m b c),p a b,p a c,q (l a b) (l a c)]
    exact (S'.laws.2 _ _ _ a b c).1
  · intro x y z a b c
    rw [q a b,p (m a b) c,p a c,p b c,q (l a c) (l b c)]
    exact (S'.laws.2 _ _ _ a b c).2.1
  · intro x y z a b c
    rw [p a b,p (l a b) c,w _ _ _ a b c]
  intro x y z a b c
  rw [p a b,p c (l a b)]
  have n := S'.anti (S'.br ⟨x,a⟩ ⟨y,b⟩) ⟨z,c⟩
  have e : S'.br (S'.br ⟨x,a⟩ ⟨y,b⟩) ⟨z,c⟩ = 1 := IU16410.Point.ext (w _ _ _ a b c)
  rw [e,one_mul] at n
  exact congrArg IU16410.Point.v n

theorem lie_guest (s : Scalars V) (a : Alphabet V.toSets s.base L)
    (n : ¬Alternation.LieCase.Failure V.toSets s.base s.A s.B s.e L E)
    (g : Derivation.Model V.toSets s.base s.A s.B s.e L E X J o I M H) :
    Natural s L E X o (act V H) ∧ ∀ x, V.mem x X → act V H V.empty x x = o := by
  have d := Derivation.scaled s.ok a g
  exact ⟨reflected s d (fun x y z b c l => Classical.byContradiction
    (fun e => n ⟨X,J,o,I,M,H,g,x,y,z,b,c,l,e⟩)),
    fun _ h => (d.agr _ _ h h).1.trans (g.1.2.2.2.1 _ h)⟩

end Labelled
end Interval
end IU1636.Relative
