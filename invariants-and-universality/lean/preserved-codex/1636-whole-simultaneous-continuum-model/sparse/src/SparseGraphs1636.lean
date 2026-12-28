import SparseFinite1636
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

def support (V : ZFCModel.{0}) (I o f : V.obj) :=
  sep V I (fun i => V.ev f i ≠ o)

theorem support_iff : V.mem i (support V I o f) ↔ V.mem i I ∧ V.ev f i ≠ o :=
  sep_iff (by cells1634) _

theorem supportD (V : ZFCModel.{0}) (I o : V.obj) : InternalFn V (support V I o) :=
  fun a => sep_df (DF.const _ I) (fun _ i => V.ev _ i ≠ o)
    (DP.eq (a.up.ev (DF.here _)) (DF.const _ _)).neg (fun _ => by cells1634)

def SparseMap (V : ZFCModel.{0}) (I X o f : V.obj) :=
  V.Map f I X ∧ FiniteSet V (support V I o f)

def graph (V : ZFCModel.{0}) (I X o f : V.obj) :=
  sep V (cross V I X) fun p => π₁ V p ≠ o ∧ V.ev f (π₀ V p) = π₁ V p

theorem graphD (V : ZFCModel.{0}) (I X o : V.obj) : InternalFn V (graph V I X o) := by
  intro _ _ f d
  exact sep_df (DF.const _ _) (fun t p => π₁ V p ≠ o ∧ V.ev (f t) (π₀ V p) = π₁ V p)
    ((DP.eq (fieldDF V true (DF.here _)) (DF.const _ _)).neg.both
      (DP.eq (d.up.ev (fieldDF V false (DF.here _))) (fieldDF V true (DF.here _))))
    (fun _ => by cells1634)

theorem graph_iff : V.mem p (graph V I X o f) ↔
    V.mem p (cross V I X) ∧ π₁ V p ≠ o ∧ V.ev f (π₀ V p) = π₁ V p :=
  sep_iff (by cells1634) _

theorem graph_pair (a : V.mem i I) (b : V.mem x X) :
    V.atPair (graph V I X o f) i x ↔ x ≠ o ∧ V.ev f i = x := by
  unfold Sets.atPair
  rw [graph_iff,and_iff_right (pair_mem a b),π₀_pair,π₁_pair]

theorem graph_fin (a : SparseMap V I X o f) :
    V.mem (graph V I X o f) (Fin V (cross V I X)) := by
  obtain ⟨S,r,u⟩ := image_family (φ:=fun i => V.ordered i (V.ev f i))
    (fun i => i.ordered ((DF.const _ f).ev i)) (support V I o f)
  refine fin_iff.mpr ⟨fun _ h => (graph_iff.mp h).1,finite_sub ?_ (finite_below u a.2)⟩
  intro p h
  obtain ⟨i,x,b,c,rfl⟩ := (cross_spec V _ _ _).mp (graph_iff.mp h).1
  obtain ⟨n,e⟩ := (graph_pair b c).mp h
  exact (r _).mpr ⟨_,support_iff.mpr ⟨b,e.symm ▸ n⟩,congrArg (V.ordered i) e⟩

theorem graph_ext (a : V.Map f I X) (b : V.Map g I X)
    (e : graph V I X o f = graph V I X o g) : f=g := by
  apply ev_ext a b
  intro i h
  by_cases p : V.ev f i = o
  · by_contra w
    have n : V.ev g i ≠ o := fun t => w (p.trans t.symm)
    have u := (graph_pair (o:=o) (f:=g) h (ev_mem b h)).mpr ⟨n,rfl⟩
    rw [←e] at u
    exact w ((graph_pair h (ev_mem b h)).mp u).2
  have u := (graph_pair (o:=o) (f:=f) h (ev_mem a h)).mpr ⟨p,rfl⟩
  rw [e] at u
  exact ((graph_pair h (ev_mem a h)).mp u).2.symm
end Sparse
end Interval
end IU1636.Relative
