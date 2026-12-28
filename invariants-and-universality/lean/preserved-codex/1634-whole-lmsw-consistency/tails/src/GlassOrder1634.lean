import GlassRaw1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Glass
open Tail (Book)
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w u' i' j' : V.obj}
open IU16410 (FiniteSet)
namespace System
variable {s : System V}

abbrev Ext (V : ZFCModel.{0}) (p q : V.obj) :=
  V.sub (grid V q) (grid V p) ∧ V.sub (opens V q) (opens V p) ∧ V.sub (bans V q) (bans V p)

def Paid (s : System V) (p : V.obj) :=
  ∀ n m x y, entry V (bans V p) n m x y →
    ∃ q, V.atPair (s.pages.sheet x y) n q ∧ Ext V p q

def Avoids (V : ZFCModel.{0}) (p : V.obj) :=
  ∀ n m x y k l, entry V (bans V p) n m x y → entry V (opens V p) n m k l →
    bit V (grid V p) x k V.empty ∨ bit V (grid V p) y l V.empty

theorem Ext.trans {p q r : V.obj} (a : Ext V p q) (b : Ext V q r) : Ext V p r :=
  ⟨fun _ h => a.1 _ (b.1 _ h),fun _ h => a.2.1 _ (b.2.1 _ h),fun _ h => a.2.2 _ (b.2.2 _ h)⟩

def order (s : System V) : Poset V where
  valid p := Form V s.X p ∧ s.Paid p ∧ Avoids V p
  below := Ext V
  refl _ _ := ⟨fun _ h => h,fun _ h => h,fun _ h => h⟩
  trans _ _ _ := Ext.trans

theorem coded_size (s : System V) :
    Coded V s.order ∧ OrderSize s.order V.omegaTwo := by
  obtain ⟨C,c⟩ := V.defineSet s.A (fun p => s.Paid p ∧ Avoids V p)
    (by unfold Paid Avoids; cells1634)
  have v (t) : V.mem t C ↔ s.order.valid t := by rw [c,s.records];exact Iff.rfl
  obtain ⟨R,r⟩ := V.defineRel C C (Ext V) (by cells1634)
  exact ⟨⟨_,_,v,r⟩,C,v,IU16410.ZFCModel.trans (sub_bound fun _ h => ((c _).mp h).1) s.size⟩

abbrev blank (V : ZFCModel.{0}) := record V V.empty V.empty V.empty

theorem high (s : System V) : s.order.valid (blank V) := by
  have w (K) : ListOf V K V.empty := ⟨V.finite_empty,fun _ h => (V.laws.empty_spec _ h).elim⟩
  refine ⟨form_rec (zero_valid V.laws.infinity.1.1 _) (w _) (w _),?_,?_⟩
  · intro n m x y h
    simp only [entry,bans,blank,record,π₁_pair] at h
    exact (V.laws.empty_spec _ h).elim
  intro n m x y k l h
  simp only [entry,bans,blank,record,π₁_pair] at h
  exact (V.laws.empty_spec _ h).elim

theorem extend (a : s.order.valid p) (c : Partial V s.X V.omega C) (d : V.sub (grid V p) C)
    (o : ListOf V V.omega O) (v : V.sub (opens V p) O)
    (b : ListOf V V.omegaTwo H) (j : V.sub (bans V p) H)
    (new : ∀ n m x y, entry V H n m x y → ¬entry V (bans V p) n m x y →
      ∃ q, V.atPair (s.pages.sheet x y) n q ∧ Ext V (record V C O H) q)
    (miss : ∀ n m x y k l, entry V H n m x y → entry V O n m k l →
      ¬ (entry V (bans V p) n m x y ∧ entry V (opens V p) n m k l) →
      bit V C x k V.empty ∨ bit V C y l V.empty) :
    Refines s.order (record V C O H) p := by
  have t : Ext V (record V C O H) p := by
    simp only [Ext,grid,opens,bans,record,π₀_pair,π₁_pair]
    exact ⟨d,v,j⟩
  refine ⟨⟨form_rec c o b,?_,?_⟩,a,t⟩
  · intro n m x y h
    simp only [entry,bans,record,π₁_pair] at h
    by_cases i : entry V (bans V p) n m x y
    · obtain ⟨q,k,e⟩ := a.2.1 _ _ _ _ i
      exact ⟨_,k,t.trans e⟩
    exact new _ _ _ _ h i
  intro n m x y k l h u
  simp only [entry,bans,opens,grid,record,π₀_pair,π₁_pair] at h u ⊢
  by_cases i : entry V (bans V p) n m x y ∧ entry V (opens V p) n m k l
  · exact (a.2.2 _ _ _ _ _ _ i.1 i.2).imp (d _) (d _)
  exact miss _ _ _ _ _ _ h u i

theorem lift_grid (a : s.order.valid p)
    (e : Refines (add V s.X V.omega) C (grid V p)) :
    Refines s.order (record V C (opens V p) (bans V p)) p :=
  extend a e.1 e.2.2 a.1.2.2.1 (fun _ h => h) a.1.2.2.2 (fun _ h => h)
    (fun _ _ _ _ h b => (b h).elim) (fun _ _ _ _ _ _ h b k => (k ⟨h,b⟩).elim)
end System
end Glass
end
end IU1634.Native
