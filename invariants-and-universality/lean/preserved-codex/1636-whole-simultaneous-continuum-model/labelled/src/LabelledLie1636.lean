import LabelledPresent1636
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

theorem lie_laws (d : Legal Q L E true γ)
    (p : Represents V Q.X J Q.plus) (t : Represents V Q.X M γ) :
    Derivation.Bracket V.toSets Q.X Q.O (V.productAt J) (V.productAt M) := by
  have w {x y} (a : V.mem x Q.X) (b : V.mem y Q.X) := (d.right a).into b
  refine ⟨fun _ a => (t.same a a).trans (d.alt rfl a),?_⟩
  intro x y z a b c
  rw [p.same b c,p.same a b,t.same a (Q.add b c),t.same (Q.add a b) c,
    t.same a b,t.same a c,t.same b c,p.same (w a b) (w a c),p.same (w a c) (w b c),
    t.same a (w b c),t.same (w a b) c,t.same b (w a c),
    d.zxy b c a,d.xyz a b c,d.zxy a c b,p.same Q.zero Q.zero,Q.right Q.zero]
  exact ⟨(d.right a).add b c,(d.left c).add a b,rfl⟩

theorem lie_present (a : Alphabet V.toSets s.base L) (d : Legal Q L E true γ) :
    ∃ J I M H, Derivation.Model V.toSets s.base s.A s.B s.e L E Q.X J Q.O I M H ∧
      DisplaysOps V L Q.X H (command Q γ) := by
  obtain ⟨H,M,c,h,t⟩ := presentation a d
  obtain ⟨J,I,u,p,g⟩ := addition Q
  have z := Expansion.compare (μ:=command Q γ) a Q.zero (run_closed c.chart) c.atSlot
  refine ⟨J,I,M,H,⟨⟨u,?_,t.table,lie_laws d p t⟩,c.chart,?_,
    Derivation.transport z s.ok (scalar_laws d.toTripleFree),h.2.2.2.2.2⟩,c⟩
  · intro x y b k
    rw [p.same b k,p.same k b,Q.comm b k]
  intro x y b k
  rw [c.atSlot z.mul b k,c.atSlot z.plus b k,c.atSlot z.neg b k,cmd0,cmd1,cmd2,
    p.same b k,t.same b k,g _ b]
  exact ⟨rfl,rfl,rfl⟩

def Embeds (V : Sets.{0}) (L X o H Y z M : V.obj) :=
  ∃ f, V.Map f X Y ∧ V.InjOn f X ∧ V.app f o = z ∧
    ∀ l x y, V.mem l L → V.mem x X → V.mem y X →
      V.app f (run V H l x y) = run V M l (V.app f x) (V.app f y)

end Labelled
end Interval
end IU1636.Relative
