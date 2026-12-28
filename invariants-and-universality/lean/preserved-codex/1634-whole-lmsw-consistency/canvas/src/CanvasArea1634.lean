import CanvasCombine1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}

def Cross (V : ZFCModel.{0}) (R S x : V.obj) :=
  ∃ i j, V.mem i S ∧ V.mem j S ∧ i ≠ j ∧ V.atPair R i x ∧ V.atPair R j x

theorem crossDP (R : V.obj) : Internal2 V (Cross V R) := by
  intro X C a b u v
  apply DP.some
  apply DP.some
  refine (DP.mem (DF.here _).up u.up.up).both ((DP.mem (DF.here _) u.up.up).both ?_)
  apply DP.both
  · unfold Ne;slots1634
  exact (DP.atPair (DF.const _ _) (DF.here _).up v.up.up).both
    (DP.atPair (DF.const _ _) (DF.here _) v.up.up)

theorem cross_set (g : System V) (s : Region V S g.T) :
    ∃ D, Region V D V.omegaTwo ∧ ∀ x, V.mem x D ↔ Cross V g.R S x := by
  obtain ⟨D,d⟩ := V.defineSet V.omegaTwo (Cross V g.R S) (crossDP _ (DF.const _ _) (DF.input _))
  obtain ⟨B,b⟩ := V.cartesian S S
  obtain ⟨L,l⟩ := V.defineRel B D
    (fun t x => ∃ i j, t = V.ordered i j ∧ i ≠ j ∧ V.atPair g.R i x ∧ V.atPair g.R j x)
    (by unfold Ne;slots1634)
  have e (x) : V.mem x D ↔ Cross V g.R S x := by
    rw [d]
    apply and_iff_right_of_imp
    rintro ⟨_,_,_,_,_,k,_⟩
    exact (g.rows.keys _ _ k).2
  refine ⟨D,⟨fun _ m => ((d _).mp m).1,?_⟩,e⟩
  apply cover_bound (r:=L) (omegaInf V) (product_low b (omegaInf V) s.2 s.2)
  · intro x hx
    obtain ⟨i,j,a,c,u,v,w⟩ := (e _).mp hx
    have k := (b (V.ordered i j)).mpr ⟨_,_,a,c,rfl⟩
    exact ⟨_,k,(l.2 _ _ k hx).mpr ⟨_,_,rfl,u,v,w⟩⟩
  intro t ht A a
  obtain ⟨i,j,hi,hj,rfl⟩ := (b _).mp ht
  have hit {x} (h : V.mem x A) : i ≠ j ∧ V.atPair g.R i x ∧ V.atPair g.R j x := by
    obtain ⟨hx,k⟩ := (a _).mp h
    obtain ⟨_,_,f,m⟩ := (l.2 _ _ ht hx).mp k
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) f
    exact m
  by_cases n : i = j
  · exact sub_bound (fun _ m => ((hit m).1 n).elim)
  obtain ⟨Z,y,k⟩ := g.rows.apart _ _ (s.1 _ hi) (s.1 _ hj) n
  exact IU16410.ZFCModel.trans (sub_bound (fun _ m => k _ (hit m).2.1 (hit m).2.2)) y

def area (g : System V) (p x : V.obj) :=
  V.mem x (vertices V p) ∨ Cross V g.R (stages V p) x

theorem area_set (h : g.full.valid p) :
    ∃ D, Region V D V.omegaTwo ∧ ∀ x, V.mem x D ↔ g.area p x := by
  obtain ⟨B,b,u⟩ := g.cross_set h.1.2.1
  exact ⟨join V (vertices V p) B,⟨fun _ m => ((join_iff _ _ _ _).mp m).elim
    (h.1.2.2.1.1 _) (b.1 _),join_bound (omegaInf V) h.1.2.2.1.2 b.2⟩,
    fun _ => (join_iff _ _ _ _).trans (or_congr_right (u _))⟩

theorem area_mask (g : System V) :
    ∃ m : Mask V V.omega g.full.valid, ∀ p q, m.Fits p q → ∀ x, V.mem x V.omegaTwo →
      g.area p x → g.area q x → (V.mem x (vertices V p) ↔ V.mem x (vertices V q)) := by
  obtain ⟨m,u⟩ := bit_mask (omegaInf V) g.full.valid V.omegaTwo g.area
    (fun i j => (DP.mem j (vtDF V i)).either (crossDP _ (stDF V i) j)) (by
      intro p hp
      obtain ⟨_,l,b⟩ := area_set hp
      exact ⟨_,l.2,fun _ m => (b _).mpr m⟩)
    (fun p x _ => V.mem x (vertices V p)) (fun i j _ => DP.mem j (vtDF V i))
  exact ⟨m,fun _ _ h _ a b c => u _ _ h _ a b c _ V.laws.infinity.1.1⟩
end System
end Canvas
end
end IU1634.Native
