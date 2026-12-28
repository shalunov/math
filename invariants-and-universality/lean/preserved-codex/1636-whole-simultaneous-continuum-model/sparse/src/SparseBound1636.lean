import SparseRead1636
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

namespace Listing
variable (q' : Listing P' Z A α)

def Covers (E t : V.obj) :=
  ∀ i, V.mem i q'.I → q'.flag i t → ∃ j, V.mem j E ∧ q'.flag j t ∧ q'.val j t = q'.val i t

theorem coversD : Internal2 V q'.Covers := by
  intro _ _ _ _ e b
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
  apply DP.imp (q'.test (DF.here _) b.up)
  apply DP.some
  exact (DP.mem (DF.here _) e.up.up).both ((q'.test (DF.here _) b.up.up).both
    (DP.eq (q'.df (DF.here _) b.up.up) (q'.df DF.here1 b.up.up)))

theorem cover (s : Subsets V q'.I F) (h : V.mem t Z) :
    FiniteSet V (α t) ↔ ∃ E, V.mem E F ∧ q'.Covers E t := by
  constructor
  · intro d
    obtain ⟨R,r⟩ := V.defineRel (α t) q'.I (fun x i => q'.flag i t ∧ q'.val i t = x)
      ((q'.test (DF.here _) (DF.const _ t)).both (DP.eq (q'.df (DF.here _) (DF.const _ t)) DF.here1))
    obtain ⟨f,m,b⟩ := select r (fun x g => (q'.iff _ h _).mp g)
    obtain ⟨E,e,a⟩ := image_sub (F:=V.ev f) (fun y => (DF.const _ f).ev y)
      (α t) q'.I (fun _ i => ev_mem m i)
    have u : V.sub E q'.I := by
      intro x y
      obtain ⟨i,p,rfl⟩ := (e x).mp y
      exact ev_mem m p
    refine ⟨_,(s.iff _).mpr ⟨u,finite_below a d⟩,?_⟩
    intro i j k
    have v := (q'.iff _ h _).mpr ⟨_,j,k,rfl⟩
    exact ⟨_,(e _).mpr ⟨_,v,ev_map m v⟩,b _ v⟩
  rintro ⟨E,e,k⟩
  obtain ⟨S,p,u⟩ := image_family (φ:=fun i => q'.val i t) (fun i => q'.df i (DF.const _ _)) E
  apply finite_sub _ (finite_below u ((s.iff _).mp e).2)
  intro x a
  obtain ⟨i,b,c,rfl⟩ := (q'.iff _ h _).mp a
  obtain ⟨j,w,_,z⟩ := k _ b c
  exact (p _).mpr ⟨_,w,z⟩

include q' in
theorem finite_event (a : Family V Z A) : Event V Z A (fun t => FiniteSet V (α t)) := by
  obtain ⟨F,s⟩ := subsets q'.small
  refine (a.some (L₀:=q'.Covers) s.low q'.coversD ?_).congr fun _ h => (q'.cover s h).symm
  intro E e
  obtain ⟨l,d⟩ := (s.iff _).mp e
  apply a.every q'.small
  · intro _ _ _ _ i t
    exact (q'.test i t).imp (DP.some ((DP.mem (DF.here _) (DF.const _ E)).both
      ((q'.test (DF.here _) t.up).both (DP.eq (q'.df (DF.here _) t.up) (q'.df i.up t.up)))))
  intro i h
  have b := a.some (L₀:=fun j t => q'.flag j t ∧ q'.val j t = q'.val i t)
    (finite_low d (omegaInf V)) (fun j t => (q'.test j t).both
      (DP.eq (q'.df j t) (q'.df (DF.const _ _) t)))
    (fun _ w => a.both (q'.active _ (l _ w))
      (P'.equal_plot a (q'.item _ (l _ w)) (q'.item i h)))
  exact (a.either (a.negate (q'.active i h)) b).congr fun _ _ => by tauto
end Listing
end Sparse
end Interval
end IU1636.Relative
