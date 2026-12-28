import CyclicSplit1636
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
namespace Cyclic
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}

def Hull (B : Point G → Prop) (x : Point G) :=
  ∀ R : V.obj, Sub (part G R) → Included B (part G R) → part G R x

theorem hullDP {P : 𝒳 → Point G → Prop} {x : 𝒳 → Point G}
    (d : DP (bindC (bindC 𝒞)) (fun t => P t.1.1 (Point.read G t.2))) (a : DG 𝒞 x) :
    DP 𝒞 (fun t => Hull (P t) (x t)) := by
  unfold Hull Included
  apply DP.every
  apply DP.imp (subDP G (DF.here _))
  apply DP.imp _ (DP.mem a.up.val (DF.here _))
  apply IU16410.DP.allG
  exact d.imp (DP.mem (DG.read (G:=G) (DF.here _)).val DF.here1)

theorem hull_group (d : Definable K') : Group (Hull K') := by
  refine ⟨fun a => hullDP (P:=fun _ => K') (d (DG.read (DF.here _))) a,
    fun r h _ => h.1,?_,?_⟩
  · exact fun _ _ a b r h i => h.2.1 _ _ (a _ h i) (b _ h i)
  exact fun _ a r h i => h.2.2 _ (a _ h i)

theorem seed (a : K' x') : Hull K' x' := fun _ _ i => i x' a

theorem mono (e : Included K' B') : Included (Hull K') (Hull B') :=
  fun _ a r h i => a r h (fun x b => i x (e x b))

theorem hull_le (b : Group B') (i : Included K' B') : Included (Hull K') B' := by
  obtain ⟨R,_,e⟩ := Definable.code (B':=B') b.1
  subst B'
  exact fun _ h => h R b.2 i

def Without (K : Point G → Prop) (x y : Point G) := K y ∧ ¬y=x

theorem withoutD (d : Definable K') (x : Point G) : Definable (Without K' x) :=
  fun u => (d u).both (IU16410.DP.eqG u (DG.const _ _)).neg

def Independent (K : Point G → Prop) :=
  ∀ x, K x → ∀ i, Hull (Without K x) (power x i) → power x i = 1

theorem independentDP (G : GroupCode V) {f : 𝒳 → V.obj} (d : DF 𝒞 f) :
    DP 𝒞 (fun t => Independent (part G (f t))) := by
  unfold Independent
  apply IU16410.DP.allG
  apply DP.imp (DP.mem (DG.read (G:=G) (DF.here _)).val d.up)
  apply DP.allN
  apply DP.imp _ (by expo1636)
  apply hullDP _ (by expo1636)
  exact (DP.mem (DG.read (G:=G) (DF.here _)).val d.up.up.up.up).both
    (IU16410.DP.eqG (DG.read (DF.here _)) (DG.read DF.here3)).neg

theorem pureDP (d : Definable B') {f : 𝒳 → V.obj} (h : DF 𝒞 f) :
    DP 𝒞 (fun t => Pure B' (Hull (part G (f t)))) := by
  unfold Pure
  apply IU16410.DP.allG
  apply DP.allN
  apply DP.imp (d (DG.read DF.here1))
  apply DP.imp
  · apply hullDP _ (by expo1636)
    exact DP.mem (DG.read (G:=G) (DF.here _)).val h.up.up.up.up
  apply IU16410.DP.exG
  apply DP.both _ (by expo1636)
  apply hullDP _ (DG.read (DF.here _))
  exact DP.mem (DG.read (G:=G) (DF.here _)).val h.up.up.up.up.up

end Cyclic
end Interval
end IU1636.Relative
