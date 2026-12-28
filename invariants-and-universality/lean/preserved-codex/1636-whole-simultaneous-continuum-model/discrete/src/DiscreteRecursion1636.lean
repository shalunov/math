import DiscreteWords1636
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
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Discrete
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
open BorelHosts (Family Event)
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {D' : Tree V} {T' : Circle V}
variable {g h v R' S' : V.obj}
variable {P' : Words V A}
variable {μ : V.obj → V.obj → V.obj}

/-- An internal action on a set of states. -/
structure Action (V : ZFCModel.{0}) (A : V.obj) where
  X : V.obj
  zero : V.obj
  step : V.obj → V.obj → V.obj
  df : Binary V step
  mem : V.mem zero X
  closed : ∀ ⦃a x⦄, V.mem a A → V.mem x X → V.mem (step a x) X

namespace Action
variable (P : Words V A) (D : Action V A)

def stable (r : V.obj) :=
  V.atPair r V.empty D.zero ∧
    ∀ a x y, V.mem a A → V.mem x P.W → V.mem y D.X → V.atPair r x y →
      V.atPair r (P.push a x) (D.step a y)

def build (x y : V.obj) := ∀ r, stable P D r → V.atPair r x y

theorem stableDP {u : 𝒳 → V.obj} (d : DF 𝒞 u) : DP 𝒞 (fun t => stable P D (u t)) := by
  unfold stable
  apply DP.both (DP.atPair d (DF.const _ _) (DF.const _ _))
  apply DP.every
  apply DP.every
  apply DP.every
  apply DP.imp (DP.mem DF.here2 (DF.const _ _))
  apply DP.imp (DP.mem DF.here1 (DF.const _ _))
  apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
  exact (DP.atPair d.up.up.up DF.here1 (DF.here _)).imp
    (DP.atPair d.up.up.up (P.dp DF.here2 DF.here1) (D.df DF.here2 (DF.here _)))

theorem buildDP {u v : 𝒳 → V.obj} (d : DF 𝒞 u) (e : DF 𝒞 v) :
    DP 𝒞 (fun t => build P D (u t) (v t)) :=
  DP.every ((stableDP P D (DF.here _)).imp (DP.atPair (DF.here _) d.up e.up))

theorem nil : build P D V.empty D.zero := fun _ h => h.1
theorem cons (a' : V.mem a A) (i : V.mem x P.W) (m : V.mem y D.X) (h : build P D x y) :
    build P D (P.push a x) (D.step a y) := fun _ c => c.2 _ _ _ a' i m (h _ c)

def layer (x y : V.obj) :=
  (x = V.empty ∧ y = D.zero) ∨ ∃ a u v, V.mem a A ∧ V.mem u P.W ∧ V.mem v D.X ∧
    build P D u v ∧ x = P.push a u ∧ y = D.step a v

theorem layerDP : IU1634.Native.Bin V (layer P D) := by
  unfold layer
  apply DP.either (by cells1634)
  apply DP.some
  apply DP.some
  apply DP.some
  apply DP.both (by cells1634)
  apply DP.both (by cells1634)
  apply DP.both (by cells1634)
  exact (buildDP P D DF.here1 (DF.here _)).both
    ((DP.eq DF.here4 (P.dp DF.here2 DF.here1)).both
      (DP.eq DF.here3 (D.df DF.here2 (DF.here _))))

theorem unroll (i : V.mem x P.W) (j : V.mem y D.X) (e : build P D x y) :
    layer P D x y := by
  obtain ⟨r,f⟩ := V.defineRel P.W D.X (layer P D) (layerDP P D)
  refine (f.2 _ _ i j).mp (e r ⟨(f.2 _ _ P.nil D.mem).mpr (.inl ⟨rfl,rfl⟩),?_⟩)
  intro a u v h b c t
  refine (f.2 _ _ (P.cons h b) (D.closed h c)).mpr (.inr ⟨_,_,_,h,b,c,?_,rfl,rfl⟩)
  rcases (f.2 _ _ b c).mp t with ⟨rfl,rfl⟩|⟨k,m,n,k',m',n',w,rfl,rfl⟩
  · exact nil P D
  exact cons P D k' m' n' w
end Action

end Discrete
end Interval
end IU1636.Relative
