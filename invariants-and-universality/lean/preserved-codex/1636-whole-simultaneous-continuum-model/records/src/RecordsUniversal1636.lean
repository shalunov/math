import RecordsBridge1636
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
namespace Records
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
open Stitch
variable {D' : GroupCode V} {m' : SortKind} {s' : Cosets.Layer G}
open Expansion
variable {c' : Character s'.K D'} {u' : Coding s' c' X}

def Atlas (m : SortKind) (L E : V.obj) (t : Cosets.Layer H) (d : Character t.K D') :=
  m.Legal t ∧ m.Models t L E ∧
  ∀ (G : GroupCode V) (s : Cosets.Layer G) (c : Character s.K D'), m.Legal s →
    m.Models s L E → V.AtMost G.carrier V.omegaTwo → ∃ q : Arrow G H, Carries s c t d q

theorem universal_records (l : GoodAlphabet V m' L) (E : V.obj) (a : Abelian D') (d : Divisible D') :
    ∃ (H : GroupCode V) (t : Cosets.Layer H) (f : Character t.K D'), Atlas m' L E t f := by
  let I := gallery D' m' L E
  have p (i) (e : V.mem i I) : Pass D' m' L E i := ((gallery_iff ..).mp e).2
  obtain ⟨X,x⟩ := domain D' (fun i b => (p i b).1)
  obtain ⟨C⟩ := bundle_of x (fun i b => (p i b).2.1)
  obtain ⟨op⟩ := operator a d I
  refine ⟨C.H,C.layer p,C.character p op,C.legal p,C.models p l,?_⟩
  intro G s c h g b
  obtain ⟨_,_,_,r,w⟩ := enter b c l h g
  exact ⟨_,C.carries p r w op⟩

theorem at_scale (v : ScaleAt V T) (l : GoodAlphabet V m' L) (E : V.obj) :
    ∃ (D H : GroupCode V) (t : Cosets.Layer H) (f : Character t.K D),
      Abelian D ∧ Divisible D ∧ V.AtMost D.carrier V.omegaTwo ∧ Receives D ∧ Atlas m' L E t f := by
  obtain ⟨D,a,d,b,r⟩ := universal_at_lambda v
  obtain ⟨H,t,f,h⟩ := universal_records l E a d
  exact ⟨D,H,t,f,a,d,b,r,h⟩
end Records
end Interval
end IU1636.Relative
