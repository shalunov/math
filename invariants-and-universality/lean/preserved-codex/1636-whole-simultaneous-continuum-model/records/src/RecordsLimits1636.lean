import RecordsAxes1636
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

variable (C : Stitch.Power G I)

def Consistent (J : V.obj) := Single (HullAt C J)

theorem varies {j : 𝒳 → V.obj} {x : 𝒳 → Point C.H} {y : 𝒳 → Point G}
    (a : DF 𝒞 j) (b : DG 𝒞 x) (c : DG 𝒞 y) :
    DP 𝒞 (fun z => HullAt C (j z) (x z) (y z)) :=
  Stitch.varying (R:=fun z => Seed C (j z)) (zeroDF _ _)
    (seedDP C a.up.up.up (DG.read DF.here1) (DG.read (DF.here _))) b c

theorem consistentDP : DP (singleC V) (Consistent C) := by
  apply IU16410.DP.allG
  exact (varies C DF.input1 (DG.const _ _) (DG.read (DF.here _))).imp (by expo1636)

theorem empty : Consistent C V.empty := by
  have z : Plane (Zero C.H G) := by
    refine ⟨⟨rfl,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      exact ⟨mul_one _,mul_one _⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨inv_one,inv_one⟩
  have w : Below (HullAt C V.empty) (Zero C.H G) := by
    refine Closure.le (zeroDF _ _) z (fun _ _ h => h) ?_
    rintro _ _ ⟨_,a,_⟩
    exact (V.laws.empty_spec _ a).elim
  exact fun _ a => (w _ _ a).2

theorem union (h : Line V L) (u : ∀ i, V.mem i L → Consistent C i) :
    Consistent C (V.sUnion L) := by
  let R (x y) := ∃ i, V.mem i L ∧ HullAt C i x y
  have f : Formula R := by
    intro _ _ _ _ a b
    apply DP.some
    exact (DP.mem (DF.here _) (DF.const _ _)).both (varies C (DF.here _) a.up b.up)
  obtain ⟨k,e⟩ := h.1
  have p : Plane R := by
    refine ⟨⟨k,e,(plane C k).1⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨i,a,l⟩ ⟨j,b,r⟩
      rcases h.2 i j a b with d|d
      · exact ⟨j,b,(plane C j).2.1 _ _ _ _ (mono C d _ _ l) r⟩
      exact ⟨i,a,(plane C i).2.1 _ _ _ _ l (mono C d _ _ r)⟩
    rintro _ _ ⟨i,a,l⟩
    exact ⟨_,a,(plane C i).2.2 _ _ l⟩
  have m : Below (HullAt C (V.sUnion L)) R := by
    apply Closure.le f p (fun _ _ a => ⟨k,e,Closure.base a⟩)
    rintro x y ⟨j,b,l⟩
    obtain ⟨i,a,r⟩ := (V.laws.union_spec _ _).mp b
    exact ⟨i,a,Closure.seed ⟨_,r,l⟩⟩
  intro y a
  obtain ⟨i,k,v⟩ := m _ _ a
  exact u _ k _ v
end Records
end Interval
end IU1636.Relative
