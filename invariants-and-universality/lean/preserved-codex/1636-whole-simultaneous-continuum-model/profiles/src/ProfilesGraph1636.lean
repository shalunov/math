import ProfilesSelect1636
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
namespace Profiles
open IU16410 (Sets GroupCode Point DG)
open scoped Classical commutatorElement
open Cyclic Cosets Exponents Stitch
open Records (Operator Internal)
open Labelled (Tags Decoder tags_low)
variable {G H D' Z' : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {x' y' z' : Point G} {a' b' : Point H} {i' j' : V.N}
variable {s' : Cosets.Layer G} {t' : Cosets.Layer H}
variable {c' : Character s'.K D'} {d' : Character t'.K D'}
variable {δ : V.obj → V.obj → V.obj}

namespace Chosen
variable (u : Chosen t' d' δ)

def left (i j : V.obj) := Point.read H (π₀ V (V.ev u.f (V.ordered i j)))
def right (i j : V.obj) := Point.read H (π₁ V (V.ev u.f (V.ordered i j)))
def legal (i j : V.obj) := Fits t' d' δ i j (u.left i j) (u.right i j)
def lt (i j : V.obj) := V.mem (V.ev u.rank i) (V.ev u.rank j)
def edge (i j : V.obj) := u.lt i j ∧ u.legal i j

theorem leftDF {p q : 𝒳 → V.obj} (a : DF 𝒞 p) (b : DF 𝒞 q) :
    DG 𝒞 (fun z => u.left (p z) (q z)) :=
  DG.read (fieldDF _ false ((DF.const _ _).ev (a.ordered b)))
theorem rightDF {p q : 𝒳 → V.obj} (a : DF 𝒞 p) (b : DF 𝒞 q) :
    DG 𝒞 (fun z => u.right (p z) (q z)) :=
  DG.read (fieldDF _ true ((DF.const _ _).ev (a.ordered b)))
theorem edgeDP {p q : 𝒳 → V.obj} (a : DF 𝒞 p) (b : DF 𝒞 q) :
    DP 𝒞 (fun z => u.edge (p z) (q z)) :=
  (DP.mem ((DF.const _ _).ev a) ((DF.const _ _).ev b)).both
    (fitsD u.binary a b _ _ (u.leftDF a b) (u.rightDF a b))

theorem linear (a : V.mem i (Idx V)) (b : V.mem j (Idx V)) :
    i=j ∨ u.lt i j ∨ u.lt j i := by
  rcases (inf_two V).1.1.2.2 _ _ (ev_mem u.rank_map a) (ev_mem u.rank_map b) with h|h
  · exact .inl (ev_inj u.rank_map u.inj a b h)
  exact .inr h
theorem ne (h : u.lt i j) : i ≠ j :=
  by intro e;subst j;exact IU16410.not_self V (V.ev u.rank i) h
theorem asymm (a : V.mem i (Idx V)) (h : u.lt i j) (b : u.lt j i) : False :=
  IU16410.not_self V _ ((inf_two V).1.1.2.1 _ (ev_mem u.rank_map a) _ b _ h)

theorem diagonal (a : V.mem i (Idx V)) (x : Point H) (h : δ i i = paint t' d' x x) :
    δ i i = paint t' d' (u.left i i) (u.left i i) :=
  (u.pick _ _ a a ⟨x,x,h,h,h,h⟩).1

theorem use_pair (a : V.mem i (Idx V)) (b : V.mem j (Idx V)) (h : u.lt i j)
    (e : Fits t' d' δ i j a' b') : u.edge i j := ⟨h,u.pick _ _ a b ⟨_,_,e⟩⟩
end Chosen
end Profiles
end Interval
end IU1636.Relative
