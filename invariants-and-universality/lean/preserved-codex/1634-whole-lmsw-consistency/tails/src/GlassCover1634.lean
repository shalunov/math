import GlassColumn1634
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

abbrev attach (V : ZFCModel.{0}) (S t : V.obj) := join V S (V.singleton t)
theorem attached (V : ZFCModel.{0}) (S t r : V.obj) :
    V.mem r (attach V S t) ↔ V.mem r S ∨ r = t := by rw [attach,join_iff,V.singleton_iff_mem]

theorem adjoin (b : ListOf V K R) (hn : V.mem n V.omega) (hm : V.mem m V.omega)
    (hx : V.mem x K) (hy : V.mem y K) : ListOf V K (attach V R (row V n m x y)) := by
  refine ⟨finite_union b.1 (V.finite_single _),?_⟩
  intro t ht
  rcases (attached _ _ _ _).mp ht with h|rfl
  · exact b.2 _ h
  exact ⟨_,_,_,_,hn,hm,hx,hy,rfl⟩

theorem new_entry {a b u v : V.obj}
    (t : entry V (attach V R (row V n m x y)) a b u v) (h : ¬entry V R a b u v) :
    a = n ∧ b = m ∧ u = x ∧ v = y := by
  obtain ⟨p,q⟩ := ordered_inj (M:=V) (((attached _ _ _ _).mp t).resolve_left h)
  exact ⟨(ordered_inj (M:=V) p).1,(ordered_inj (M:=V) p).2,ordered_inj (M:=V) q⟩

def Covers (V : ZFCModel.{0}) (n m x y p : V.obj) :=
  ∃ k l, entry V (opens V p) n m k l ∧ bit V (grid V p) x k V.one ∧ bit V (grid V p) y l V.one

theorem cover (a : s.order.valid p) (hn : V.mem n V.omega) (hm : V.mem m V.omega)
    (hx : V.mem x V.omegaTwo) (hy : V.mem y V.omegaTwo)
    (free : ¬ entry V (bans V p) n m x y) :
    ∃ q, Refines s.order q p ∧ Covers V n m x y q := by
  have b := a.1.2.2.2
  obtain ⟨S,f,u,z⟩ := finite_pic (F:=fun t => π₀ V (π₁ V t))
    (fun e => fieldDF V false (fieldDF V true e)) b.1 (X:=V.omegaTwo) (by
      intro t ht
      obtain ⟨_,_,_,_,_,_,i,_,rfl⟩ := b.2 _ ht
      simpa only [row,π₁_pair,π₀_pair] using i)
  obtain ⟨T,g,v,w⟩ := finite_pic (F:=fun t => π₁ V (π₁ V t))
    (fun e => fieldDF V true (fieldDF V true e)) b.1 (X:=V.omegaTwo) (by
      intro t ht
      obtain ⟨_,_,_,_,_,_,_,i,rfl⟩ := b.2 _ ht
      simpa only [row,π₁_pair] using i)
  obtain ⟨C,k,c,hk,ck,off⟩ := column s.coords a.1.2.1 f u hx
  obtain ⟨D,l,d,hl,dl,off'⟩ := column s.coords c.1 g v hy
  let O := attach V (opens V p) (row V n m k l)
  have t := adjoin a.1.2.2.1 hn hm hk hl
  refine ⟨record V D O (bans V p),?_,?_⟩
  · apply extend a d.1 (d.trans c).2.2 t (fun _ h => (attached _ _ _ _).mpr (.inl h)) b
      (fun _ h => h) (fun _ _ _ _ u v => (v u).elim)
    intro n' m' i j k' l' hi h ne
    obtain ⟨rfl,rfl,rfl,rfl⟩ := new_entry h (fun h => ne ⟨hi,h⟩)
    by_cases e : i = x
    · subst i
      have r := w _ hi
      simp only [row,π₁_pair] at r
      exact .inr (off' _ r (fun z => free (z ▸ hi)))
    have r := z _ hi
    simp only [row,π₀_pair,π₁_pair] at r
    exact .inl (d.2.2 _ (off _ r e))
  simp only [Covers,opens,grid,record,π₀_pair,π₁_pair]
  exact ⟨_,_,(attached _ _ _ _).mpr (.inr rfl),d.2.2 _ ck,dl⟩

end System
end Glass
end
end IU1634.Native
