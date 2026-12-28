import SparseLists1636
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
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}

variable (P' : Presentation V X)

def present (S i : V.obj) := ∃ x, unique P' S i x
def bit (S i k : V.obj) := ∃ x, unique P' S i x ∧ V.mem k (P'.put x)

theorem presentD : Internal2 V (present P') :=
  fun a b => DP.some (uniqueD _ a.up b.up (DF.here _))

theorem bitD {u v w : 𝒳 → V.obj} (a : DF 𝒞 u) (b : DF 𝒞 v) (c : DF 𝒞 w) :
    DP 𝒞 (fun z => bit P' (u z) (v z) (w z)) :=
  DP.some ((uniqueD _ a.up b.up (DF.here _)).both (DP.mem c.up (P'.encode (DF.here _))))

def flags (I S : V.obj) := mask V I (present P' S)
def data (I S : V.obj) := mask V (cross V I P'.K) fun p => bit P' S (π₀ V p) (π₁ V p)

theorem present_pred (S : V.obj) : Predicate V (present P' S) :=
  presentD _ (DF.const _ _) (DF.input _)
theorem bit_pred (S : V.obj) : Predicate V (fun p => bit P' S (π₀ V p) (π₁ V p)) :=
  bitD _ (DF.const _ _) (fieldDF V false (DF.input _)) (fieldDF V true (DF.input _))

theorem flagsD (I : V.obj) : InternalFn V (flags P' I) :=
  fun h => mask_df _ (p:=fun _ => present P' _) (fun _ => present_pred _ _)
    (presentD _ h.up (DF.here _))

theorem dataD (I : V.obj) : InternalFn V (data P' I) :=
  fun h => mask_df _ (p:=fun _ p => bit P' _ (π₀ V p) (π₁ V p)) (fun _ => bit_pred _ _)
    (bitD _ h.up (fieldDF _ false (DF.here _)) (fieldDF _ true (DF.here _)))

theorem flags_mem (I S : V.obj) : V.mem (flags P' I S) (V.power I) :=
  mask_mem _ (present_pred _ _)
theorem data_mem (I S : V.obj) : V.mem (data P' I S) (V.power (cross V I P'.K)) :=
  mask_mem _ (bit_pred _ _)

theorem flags_iff (u : V.mem i I) :
    V.mem i (flags P' I S) ↔ present P' S i :=
  (mask_iff _ (present_pred _ _) _).trans (and_iff_right u)

theorem data_iff (u : V.mem i I) (v : V.mem k P'.K) :
    V.atPair (data P' I S) i k ↔ bit P' S i k := by
  unfold Sets.atPair data
  rw [mask_iff _ (bit_pred P' S),and_iff_right (pair_mem u v),π₀_pair,π₁_pair]

theorem bits_eq (u : V.mem i I) (a : V.mem x X) (h : unique P' S i x) :
    column V P'.K i (data P' I S) = P'.put x := by
  apply sub_ext (column_mem _ _ _ _) (P'.codes _ a)
  intro k v
  refine (column_bit _ _ v).trans ((data_iff _ u v).trans ?_)
  refine ⟨?_,fun b => ⟨x,h,b⟩⟩
  rintro ⟨y,c,d⟩
  rwa [h.2.2 _ c.1 c.2.1] at d
end Sparse
end Interval
end IU1636.Relative
