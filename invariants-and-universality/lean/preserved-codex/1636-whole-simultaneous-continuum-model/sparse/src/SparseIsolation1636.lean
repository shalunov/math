import SparseCells1636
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

def unique (P' : Presentation V X) (S i x : V.obj) :=
  V.mem x S ∧ cell P' i x ∧ ∀ y, V.mem y S → cell P' i y → y = x

theorem uniqueD (P' : Presentation V X) {u v w : 𝒳 → V.obj}
    (a : DF 𝒞 u) (b : DF 𝒞 v) (c : DF 𝒞 w) :
    DP 𝒞 (fun z => unique P' (u z) (v z) (w z)) :=
  (DP.mem c a).both ((cellD P' b c).both (DP.every ((DP.mem (DF.here _) a.up).imp
    ((cellD P' b.up (DF.here _)).imp (DP.eq (DF.here _) c.up)))))

theorem isolated (s : Subsets V P'.K F) (u : V.sub S X) (l : FiniteSet V S) (h : V.mem x S) :
    ∃ i, V.mem i (Base V F) ∧ unique P' S i x := by
  obtain ⟨B,b⟩ := V.defineSet S (fun y => ¬ y = x) (by cells1634)
  obtain ⟨R,r⟩ := V.defineRel B P'.K
    (fun y k => ¬ (V.mem k (P'.put y) ↔ V.mem k (P'.put x)))
    (((DP.mem (DF.here _) (P'.encode DF.here1)).iff (DP.mem (DF.here _) (DF.const _ _))).neg)
  obtain ⟨f,a,e⟩ := select r (fun _ y =>
    witness P' (u _ h) (u _ ((b _).mp y).1) ((b _).mp y).2)
  obtain ⟨I,p,q⟩ := image_sub (F:=V.ev f) (fun t => (DF.const _ _).ev t) B P'.K
    (fun _ m => ev_mem a m)
  have i : V.sub I P'.K := by
    intro t ht
    obtain ⟨y,m,rfl⟩ := (p _).mp ht
    exact ev_mem a m
  have m := finite_below q (finite_sub (fun _ w => ((b _).mp w).1) l)
  obtain ⟨J,j⟩ := V.defineSet I (fun k => V.mem k (P'.put x)) (by cells1634)
  have k : V.sub J I := fun _ w => ((j _).mp w).1
  have d : V.mem I F := (s.iff _).mpr ⟨i,m⟩
  have z : V.mem J F := (s.iff _).mpr ⟨fun _ w => i _ (k _ w),finite_sub k m⟩
  refine ⟨_,pair_mem d z,h,?_,?_⟩
  · simp only [cell,π₀_pair,π₁_pair]
    exact fun _ g => by rw [j,and_iff_right g]
  intro y hy c
  by_contra n
  have t := (b _).mpr ⟨hy,n⟩
  have v := (p _).mpr ⟨_,t,ev_map a t⟩
  simp only [cell,π₀_pair,π₁_pair] at c
  exact e _ t ((c _ v).trans ((j _).trans (and_iff_right v)))
end Sparse
end Interval
end IU1636.Relative
