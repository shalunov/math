import SparseRecords1636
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

def found (I y x : V.obj) :=
  ∃ i, V.mem i I ∧ active V I i y ∧ entry P' I i y = x

theorem foundD (I : V.obj) : Internal2 V (found P' I) :=
  fun y x => DP.some ((DP.mem (DF.here _) (DF.const _ I)).both
    ((activeD _ _ (DF.here _) y.up).both (DP.eq (entryD _ _ (DF.here _) y.up) x.up)))

def read (I y : V.obj) := sep V X (found P' I y)

theorem readD (I : V.obj) : InternalFn V (read P' I) :=
  fun y => sep_df (DF.const _ X) (fun _ => found P' I _)
    (foundD _ _ y.up (DF.here _)) (fun _ => foundD _ _ (DF.const _ _) (DF.input _))

theorem read_iff : V.mem x (read P' I y) ↔ found P' I y x := by
  have w : DP (singleC V) (found P' I y) := foundD _ _ (DF.const _ _) (DF.input _)
  exact (sep_iff w _).trans ⟨And.right,fun h => ⟨by
    obtain ⟨i,_,_,rfl⟩ := h
    exact entry_mem _ _ _ _,h⟩⟩

theorem read_sub (I y : V.obj) : V.sub (read P' I y) X := by
  intro x h
  obtain ⟨i,_,_,rfl⟩ := (read_iff _).mp h
  exact entry_mem _ _ _ _

theorem read_eq (s : Subsets V P'.K F) (a : V.sub S X) (b : FiniteSet V S) :
    read P' (Base V F) (code P' (Base V F) S) = S := by
  apply V.laws.ext
  intro x
  rw [read_iff]
  constructor
  · rintro ⟨i,u,p,rfl⟩
    obtain ⟨y,h⟩ := (on_code P' u).mp p
    rw [read_code _ u (a _ h.1) h]
    exact h.1
  intro h
  obtain ⟨i,u,g⟩ := isolated s a b h
  exact ⟨_,u,(on_code _ u).mpr ⟨x,g⟩,read_code _ u (a _ h) g⟩

def fromRows (u : V.AtMost I V.omega) (a : Family V Z A)
    (d : InternalFn V α) (b : Signal V Z A (domain P' I) α) :
    Listing P' Z A (fun t => read P' I (α t)) where
  I := I
  small := u
  source := fun t => readD _ _ (d t)
  flag i t := active V I i (α t)
  val i t := entry P' I i (α t)
  test := fun i t => activeD _ _ i (d t)
  df := fun i t => entryD _ _ i (d t)
  active := fun _ h => active_event _ h b
  item := fun _ h => entry_plot _ a d h b
  iff := fun _ _ _ => read_iff _

end Sparse
end Interval
end IU1636.Relative
