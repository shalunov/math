import StitchRings1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Stitch
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}

namespace Rings
open SortKind
open Expansion
variable {N : V.obj}

theorem original (a : Alphabet V.toSets V.empty L) (h : Expansion.Fits V.toSets V.empty A B e L E X o N M)
    (b : ¬ FailsTriple V.toSets V.empty A B e L E) :
    ∃ (G : GroupCode V) (s : Cosets.Layer G), G.carrier = X ∧ G.id = o ∧
      ring.Legal s ∧ ring.Models s L E ∧ DisplaysOps V L G.carrier N (ring.op s) := by
  obtain ⟨d⟩ := ofFits a h b
  let s := d.prod.layer
  have h : Expansion.Fits V.toSets V.empty A B e L E d.G.carrier d.G.id N M := by
    rw [d.carrier,d.point]; exact h
  have u : DisplaysOps V L d.G.carrier N (ring.op s) := by
    refine ⟨h.1,?_⟩
    intro k x y l v w
    rw [(displays h.1).atSlot l v w]
    obtain ⟨x,rfl⟩ := all _ v
    obtain ⟨y,rfl⟩ := all _ w
    rcases (a _).mp l with rfl|rfl|rfl|⟨_,m,_⟩
    · exact (d.mul x y).symm.trans (bracket s x y).symm
    · exact (d.plus x y).symm.trans (times s x y).symm
    · exact (d.neg x y).symm.trans (minus s x y).symm
    exact (V.laws.empty_spec _ m).elim
  exact ⟨_,s,d.carrier,d.point,d.prod.add,
    (Language.equations (fun _ l _ _ i j => u.atSlot l i j)).mp h.2.2.2.2.2,u⟩

theorem embeds {s : Cosets.Layer G} {t : Cosets.Layer H}
    (a : DisplaysOps V L G.carrier N (ring.op s)) (b : DisplaysOps V L H.carrier M (ring.op t))
    (v : Embeds s t) : Labelled.Embeds V.toSets L G.carrier G.id N H.carrier H.id M := by
  obtain ⟨f,p,k⟩ := v
  refine ⟨f,p.1.1,p.2,p.1.2.1,?_⟩
  intro l x y e i j
  rw [a.atSlot e i j,b.atSlot e (p.1.1.2 _ i).1 (p.1.1.2 _ j).1]
  obtain ⟨x,rfl⟩ := all _ i
  obtain ⟨y,rfl⟩ := all _ j
  let q := Arrow.ofMap p.1
  change V.app f (ring.op s l x.v y.v) = ring.op t l (q.val x).v (q.val y).v
  rw [ring.at_point,ring.at_point]
  exact congrArg Point.v (ring.natural s t q k l x y)
end Rings

def OneGroup (V : Sets.{0}) (E : V.obj) :=
  ∃ Y M o I, Conjugation.Book V Y M o I E ∧ V.AtMost Y V.omegaTwo ∧
    ∀ X N z J, Conjugation.Book V X N z J E → V.AtMost X V.omegaTwo →
      Language.Hom V X N Y M

def PositiveGroup (V : Sets.{0}) :=
  ∀ E, ¬Alternation.GroupCase.Failure V E → OneGroup V E

def PositiveRing (V : Sets.{0}) :=
  ∀ A B e L, Expansion.Alphabet V V.empty L → ∀ E,
    ¬Expansion.FailsTriple V V.empty A B e L E → Labelled.OneAssoc V V.empty A B e L E
end Stitch
end Interval
end IU1636.Relative
