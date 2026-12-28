import StitchSingle1636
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

variable {s : Cosets.Layer G} {t : Cosets.Layer H}

def Matched (s : Cosets.Layer G) (t : Cosets.Layer H)
    (F S T : Point G → Point H → Prop) :=
  ∀ x y z w, S x y → T z w → F (s.br x z) (t.br y w)

def CentralPairs (s : Cosets.Layer G) (t : Cosets.Layer H)
    (F : Point G → Point H → Prop) :=
  ∀ x y, F x y → s.K x ∧ t.K y

theorem pair_left (d : Formula F') (p : Plane F') (c : CentralPairs s t F')
    (e : Matched s t F' S' P') : Matched s t F' (Closure F' S') P' := by
  intro x y z w a b
  let R (u v) := F' (s.br u z) (t.br v w)
  have f : Formula R := fun i j => d (s.df i (DG.const _ _)) (t.df j (DG.const _ _))
  have g : Plane R := by
    unfold R
    refine ⟨by dsimp only;rw [s.zero,t.zero];exact p.1,?_,?_⟩
    · intro i j k l h m
      rw [s.left,t.left]
      exact p.2.1 _ _ _ _ h m
    intro i j h
    rw [s.neg,t.neg]
    exact p.2.2 _ _ h
  refine Closure.le f g ?_ (fun i j h => e i j _ _ h b) _ _ a
  intro i j h
  unfold R
  rw [(s.kill _ (c i j h).1 z).1,(t.kill _ (c i j h).2 w).1]
  exact p.1

theorem pairs (d : Formula F') (p : Plane F') (c : CentralPairs s t F')
    (e : Matched s t F' S' S') : Matched s t F' (Closure F' S') (Closure F' S') := by
  intro x y z w a b
  let R (u v) := F' (s.br x u) (t.br y v)
  have f : Formula R := fun i j => d (s.df (DG.const _ _) i) (t.df (DG.const _ _) j)
  have g : Plane R := by
    unfold R
    refine ⟨by dsimp only;rw [s.unit,t.unit];exact p.1,?_,?_⟩
    · intro i j k l h m
      rw [s.right,t.right]
      exact p.2.1 _ _ _ _ h m
    intro i j h
    rw [s.opposite,t.opposite]
    exact p.2.2 _ _ h
  refine Closure.le f g ?_ (fun i j h => pair_left d p c e _ _ i j a h) _ _ b
  intro i j h
  unfold R
  rw [(s.kill _ (c i j h).1 x).2,(t.kill _ (c i j h).2 y).2]
  exact p.1

def commLayer (s : Cosets.Layer G) : Cosets.Layer G :=
  groupLayer (fun x y z => commutatorElement_eq_one_iff_mul_comm.mpr
    (s.central.center _ (s.central.small x y) z))

theorem comms (d : Formula F') (p : Plane F') (c : CentralPairs s t F')
    (e : Compatible F' S') : Compatible F' (Closure F' S') :=
  pairs (s:=commLayer s) (t:=commLayer t) d p
    (fun _ _ h => ⟨s.central.center _ (c _ _ h).1,t.central.center _ (c _ _ h).2⟩) e
end Stitch
end Interval
end IU1636.Relative
