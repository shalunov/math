import StripConditions1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Strip
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w i' j' : V.obj}
open Glass.System (assemble)
namespace Grid
variable {s : Grid V}

def Quiet (s : Grid V) (i T : V.obj) :=
  ∃ D, V.AtMost D V.omega ∧ ∀ j p, V.mem j V.omegaOne → V.atPair T j p →
    Uses V p (s.addr i j) → V.mem j D

def Banks (s : Grid V) (i B : V.obj) :=
  ∀ T, V.mem T B ↔ V.sub T s.Y ∧ s.Quiet i T

theorem banks (s : Grid V) (i : V.obj) : ∃ B, s.Banks i B := by
  obtain ⟨B,b⟩ := V.defineSet (V.power s.Y) (s.Quiet i) (by
    unfold Quiet Uses
    apply DP.some
    apply DP.both (DP.bound (DF.here _) (DF.const _ _))
    cells1634)
  exact ⟨_,fun _ => (b _).trans (and_congr_left fun _ => V.laws.power_spec _ _)⟩

theorem valid_entry (v : V.sub T s.Y) (h : V.atPair T j p) : s.order.valid p := by
  obtain ⟨_,_,_,b,e⟩ := (s.forms _).mp (v _ h)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  exact (s.cond _).mp b

theorem position_set (s : Grid V) (i₀ : V.InfiniteCard K) (a : V.AtMost R K)
    (v : ∀ t, V.mem t R → s.order.valid (π₁ V t)) :
    ∃ W, V.AtMost W K ∧ ∀ t x, V.mem t R → Uses V (π₁ V t) x → V.mem x W := by
  obtain ⟨Z,b,e⟩ := fold (fieldDF V true) i₀ a (fun _ h =>
    IU16410.ZFCModel.trans (support (v _ h)) (sub_bound (inf_sub i₀)))
  obtain ⟨W,w⟩ := V.defineSet s.X (fun x => ∃ t, V.mem t R ∧ Uses V (π₁ V t) x)
    (by unfold Uses;cells1634)
  obtain ⟨L,l⟩ := V.defineRel W Z (fun x z => π₀ V z = x) (by cells1634)
  have bound : V.AtMost W Z := by
    apply disjoint_codes l
    · intro x hx
      obtain ⟨_,t,ht,y,g⟩ := (w _).mp hx
      exact ⟨_,(e _).mpr ⟨_,ht,g⟩,π₀_pair _ _ _⟩
    exact fun _ _ _ _ _ _ a b => a.symm.trans b
  refine ⟨_,IU16410.ZFCModel.trans bound b,?_⟩
  rintro t x h ⟨y,f⟩
  obtain ⟨_,d,_,m⟩ := v _ h
  exact (w _).mpr ⟨d _ (pair_domain m f).1,t,h,y,f⟩

theorem few (hi : V.mem i V.omegaTwo) (b : V.AtMost W V.omega) (s : Grid V) :
    ∃ D, V.AtMost D V.omega ∧ ∀ j, V.mem j V.omegaOne → V.mem (s.addr i j) W → V.mem j D := by
  obtain ⟨D,d⟩ := V.defineSet V.omegaOne (fun j => V.mem (s.addr i j) W) (by cells1634)
  obtain ⟨R,r⟩ := V.defineRel D W (fun j t => t = s.addr i j) (by cells1634)
  refine ⟨D,IU16410.ZFCModel.trans (disjoint_codes r
    (fun _ h => ⟨_,((d _).mp h).2,rfl⟩) ?_) b,fun _ u v => (d _).mpr ⟨u,v⟩⟩
  intro j k t p q _ a c
  exact (distinct hi ((d _).mp p).1 hi ((d _).mp q).1 (a.symm.trans c)).2

theorem unused (s : Grid V) (b : V.AtMost W V.omegaOne) :
    ∃ i, V.mem i V.omegaTwo ∧ ∀ j, V.mem j V.omegaOne → ¬V.mem (s.addr i j) W := by
  obtain ⟨D,d⟩ := V.defineSet V.omegaTwo (fun i => ∃ j, V.mem j V.omegaOne ∧ V.mem (s.addr i j) W)
    (by cells1634)
  obtain ⟨R,r⟩ := V.defineRel D W (fun i t => ∃ j, V.mem j V.omegaOne ∧ t = s.addr i j)
    (by cells1634)
  have m : V.AtMost D W := by
    apply disjoint_codes r
    · intro i hi
      obtain ⟨_,j,u,v⟩ := (d _).mp hi
      exact ⟨_,v,_,u,rfl⟩
    rintro x y _ hx hy _ ⟨_,j,a⟩ ⟨_,k,c⟩
    exact (distinct ((d _).mp hx).1 j ((d _).mp hy).1 k (a.symm.trans c)).1
  obtain ⟨i,hi,h⟩ := gap V.laws.omegaTwo_spec (IU16410.ZFCModel.trans m b)
  exact ⟨_,hi,fun _ hj t => h ((d _).mpr ⟨hi,_,hj,t⟩)⟩

end Grid
end Strip
end
end IU1634.Native
