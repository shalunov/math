import DiscreteFlatten1636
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
variable {s N : V.obj}

theorem Records.place {C : Cube G I} (R : Records P' C.H S X M s d p L)
    (B : Cube G (cross V P'.W I)) (t : ∀ a, V.mem a A → V.app T a = (shifts P' B).table a) :
    ∃ h, Placed V.toSets S X M L B.H.carrier B.H.mul h ∧ Commutes V.toSets A X s d p T h := by
  obtain ⟨f,m,v⟩ := V.func L B.H.carrier R.flat (R.flatD (DF.input V)) (fun _ _ => R.member B _)
  have eq (i x) (j : V.mem i S) (b : V.mem x (V.app X i)) :
      V.app f (V.ordered i x) = (R.entryAt B (V.ordered i x)).v :=
    (ev_map m (cell R.l j b)).symm.trans (v _ (cell R.l j b))
  refine ⟨f,⟨m,?_⟩,?_⟩
  · intro i j x y b c
    rw [eq _ _ j b,eq _ _ j c,eq _ _ j (R.u.pair j b c)]
    exact ⟨fun h => R.separate B j b c (Point.ext h),congrArg Point.v (R.adds B j b c)⟩
  intro a e x b
  rw [eq _ _ (R.u.dst.2 _ e).1 ((R.u.act e).1.2 _ b).1,eq _ _ (R.u.src.2 _ e).1 b,t _ e]
  exact congrArg Point.v (R.follows B e b)

theorem cycles (V : ZFCModel.{0}) : Cycles V.toSets := by
  intro A k
  obtain ⟨P⟩ := words k
  obtain ⟨D⟩ := tree V
  obtain ⟨U⟩ := circle V
  obtain ⟨C⟩ := cube U.swap D.nodes
  obtain ⟨B⟩ := cube U.swap (cross V P.W D.nodes)
  obtain ⟨T,t,v⟩ := (shifts P B).listed
  have j := product_low (cross_spec V _ _) (omegaInf V) P.small D.small
  refine ⟨_,_,_,_,_,T,standard_abelian B j U.count,t,?_,?_⟩
  · intro a e
    rw [v _ e]
    exact ⟨(shifts P B).unary e,(shifts P B).preserves e⟩
  intro S X M s d p _ u
  obtain ⟨L,l⟩ := bundle u.1
  obtain ⟨R⟩ := records P C.H u l (accepts C)
  obtain ⟨h,w⟩ := R.place B v
  exact ⟨_,h,l,w⟩
end Discrete
end Interval
end IU1636.Relative
