import DiscreteShifts1636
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

def shifts (P : Words V A) (B : Cube G (cross V P.W I)) : Shift B A where
  index a t := V.ordered (P.push a (π₀ V t)) (π₁ V t)
  df := fun h k => (P.dp h (fieldDF V false k)).ordered (fieldDF V true k)
  inside := by
    intro a t h e
    obtain ⟨w,i,j,l,rfl⟩ := (cross_spec V _ _ _).mp e
    rw [π₀_pair,π₁_pair]
    exact pair_mem (P.cons h j) l

theorem shift_at (B : Cube G (cross V P'.W I)) (e : V.mem a A) (l : V.mem w P'.W)
    (v : V.mem i I) (x : Point B.H) :
    B.get ((shifts P' B).apply e x) (V.ordered w i) = B.get x (V.ordered (P'.push a w) i) := by
  rw [(shifts P' B).at_coord e x (pair_mem l v)]
  simp only [shifts,π₀_pair,π₁_pair]

variable {C : Cube G I} {B : Cube G (cross V P'.W I)}
namespace Records
variable (R : Records P' C.H S X M s d p L)

def flat (t : V.obj) := vec V (cross V P'.W I) fun k =>
  (C.get (R.val t (π₀ V k)) (π₁ V k)).v

theorem entryD {u v : 𝒳 → V.obj} (a : DF 𝒞 u) (b : DF 𝒞 v) :
    DG 𝒞 (fun z => C.get (R.val (u z) (π₀ V (v z))) (π₁ V (v z))) :=
  C.df (DG.read (((DF.const _ R.b).ev (fieldDF V false b)).ev a)) (fieldDF V true b)

theorem entry (t) : InternalFn V (fun k => (C.get (R.val t (π₀ V k)) (π₁ V k)).v) :=
  fun e => (R.entryD (DF.const _ _) e).val

theorem flatD : InternalFn V R.flat := by
  intro _ _ u a
  exact vectorsDF (φ:=fun z k => (C.get (R.val (u z) (π₀ V k)) (π₁ V k)).v)
    (fun _ => R.entry _) (R.entryD a.up.up (DF.here _)).val

theorem member (B : Cube G (cross V P'.W I)) (t) : V.mem (R.flat t) B.H.carrier :=
  (B.carrier _).mpr (vector (R.entry _) fun _ _ => Point.mem _)

def entryAt (B : Cube G (cross V P'.W I)) (t : V.obj) : Point B.H := ⟨_,R.member B t⟩

theorem at_pair (B : Cube G (cross V P'.W I)) (t)
    (a : V.mem w P'.W) (k : V.mem i I) :
    B.get (R.entryAt B t) (V.ordered w i) = C.get (R.val t w) i := by
  apply Point.ext
  rw [Cube.get,point_v (B.map _) (pair_mem a k)]
  have e := read (α:=fun k => (C.get (R.val t (π₀ V k)) (π₁ V k)).v) (R.entry t) (fun _ _ => Point.mem _) (pair_mem a k)
  rw [π₀_pair,π₁_pair] at e
  exact e

theorem separate (B : Cube G (cross V P'.W I)) (j : V.mem i S)
    (a : V.mem x (V.app X i)) (b : V.mem y (V.app X i))
    (e : R.entryAt B (V.ordered i x) = R.entryAt B (V.ordered i y)) : x=y := by
  apply R.faithful j a b
  apply C.ext
  intro k hk
  rw [←R.at_pair B _ P'.nil hk,←R.at_pair B (V.ordered i y) P'.nil hk,e]

theorem adds (B : Cube G (cross V P'.W I)) (j : V.mem i S)
    (a : V.mem x (V.app X i)) (b : V.mem y (V.app X i)) :
    R.entryAt B (V.ordered i (V.productAt (V.app M i) x y)) =
      R.entryAt B (V.ordered i x) * R.entryAt B (V.ordered i y) := by
  apply B.ext
  intro k hk
  obtain ⟨w,t,h,l,rfl⟩ := (cross_spec V _ _ _).mp hk
  rw [B.times (pair_mem h l),R.at_pair B _ h l,R.at_pair B _ h l,R.at_pair B _ h l,
    R.product j a b h,C.times l]

theorem follows (B : Cube G (cross V P'.W I)) (e : V.mem a A)
    (b : V.mem x (V.app X (V.app s a))) :
    R.entryAt B (V.ordered (V.app d a) (V.app (V.app p a) x)) =
      (shifts P' B).apply e (R.entryAt B (V.ordered (V.app s a) x)) := by
  apply B.ext
  intro k hk
  obtain ⟨w,t,h,l,rfl⟩ := (cross_spec V _ _ _).mp hk
  rw [shift_at B e h l,R.at_pair B _ h l,R.at_pair B _ (P'.cons e h) l,R.across e h b]
end Records

end Discrete
end Interval
end IU1636.Relative
