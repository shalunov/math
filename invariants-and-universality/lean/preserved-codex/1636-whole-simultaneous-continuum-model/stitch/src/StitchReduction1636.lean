import StitchOriginal1636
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

namespace SortKind
variable {m : SortKind}

def Realizes (m : SortKind) (L E : V.obj) (t : Cosets.Layer H) :=
  ∀ (G : GroupCode V) (s : Cosets.Layer G), m.Legal s → m.Models s L E →
    V.AtMost G.carrier V.omegaTwo → Embeds s t

theorem group_case (t : Cosets.Layer H) (b : V.AtMost H.carrier V.omegaTwo)
    (h : group.Models t V.two E) (e : group.Realizes V.two E t)
    (a : ¬Alternation.GroupCase.Failure V.toSets E) : OneGroup V.toSets E := by
  refine ⟨_,_,_,_,(Conjugation.book H).mpr ((group_models t).mp h),b,?_⟩
  intro X M o I w u
  let G := Conjugation.group w.1
  let s := ofBook w a
  have p : group.Models s V.two E := (group_models s).mpr ((Conjugation.book G).mp w)
  obtain ⟨f,j,_⟩ := e G s (fun _ _ => rfl) p u
  exact (Conjugation.embedding_iff G H).mpr ⟨f,j⟩

theorem ring_case (t : Cosets.Layer H) (b : V.AtMost H.carrier V.omegaTwo)
    (h : ring.Models t L E) (r : ring.Legal t) (e' : ring.Realizes L E t)
    (a : Expansion.Alphabet V.toSets V.empty L)
    (v : ¬Expansion.FailsTriple V.toSets V.empty A B e L E) :
    Labelled.OneAssoc V.toSets V.empty A B e L E := by
  obtain ⟨J,M,k,q⟩ := Rings.present t a r h A B e
  refine ⟨_,_,_,_,k,b,?_⟩
  intro X o N P g y
  obtain ⟨G,s,rfl,rfl,z,w,u⟩ := Rings.original a g v
  exact Rings.embeds u q (e' _ s z w y)

theorem to_full (v : ScaleAt V T) (t : Cosets.Layer H) (b : V.AtMost H.carrier V.omegaTwo)
    (l : m.Legal t) (h : m.Models t L E)
    (e : ∀ (G : GroupCode V) (s : Cosets.Layer G), m.Legal s → m.Models s L E →
      V.AtMost G.carrier V.omegaTwo → Charts s t) :
    ∃ (J : GroupCode V) (w : Cosets.Layer J), V.AtMost J.carrier V.omegaTwo ∧
      m.Legal w ∧ m.Models w L E ∧ m.Realizes L E w := by
  obtain ⟨J,w,p,q,u,y⟩ := reduce v b l h
  exact ⟨J,w,p,q,u,fun _ s a c d => y _ s (e _ _ a c d)⟩
end SortKind
end Stitch
end Interval
end IU1636.Relative
