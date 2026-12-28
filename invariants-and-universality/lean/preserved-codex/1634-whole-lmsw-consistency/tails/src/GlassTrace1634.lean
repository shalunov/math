import GlassCover1634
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

theorem forbid (a : s.order.valid p) (hn : V.mem n V.omega)
    (hx : V.mem x V.omegaTwo) (hy : V.mem y V.omegaTwo)
    (t : V.atPair (s.pages.sheet x y) n q) (u : Ext V p q) :
    ∃ r, Refines s.order r p ∧ ∃ m, V.mem m V.omega ∧ entry V (bans V r) n m x y := by
  have b := a.1.2.2.1
  obtain ⟨m,hm,f⟩ := fresh (F:=fun t => π₁ V (π₀ V t))
    (fun e => fieldDF V true (fieldDF V false e)) b.1 (by
      intro t ht
      obtain ⟨_,_,_,_,_,i,_,_,rfl⟩ := b.2 _ ht
      simpa only [row,π₁_pair,π₀_pair] using i)
  let H := attach V (bans V p) (row V n m x y)
  have w := adjoin a.1.2.2.2 hn hm hx hy
  have j : V.sub (bans V p) H := fun _ h => (attached _ _ _ _).mpr (.inl h)
  refine ⟨record V (grid V p) (opens V p) H,?_,m,hm,?_⟩
  · apply extend a a.1.2.1 (fun _ h => h) b (fun _ h => h) w j
    · intro i g x' y' h l
      obtain ⟨rfl,rfl,rfl,rfl⟩ := new_entry h l
      refine ⟨_,t,Ext.trans (q:=p) ?_ u⟩
      simp only [Ext,grid,opens,bans,record,π₀_pair,π₁_pair]
      exact ⟨fun _ h => h,fun _ h => h,j⟩
    intro i g x' y' k l h v ne
    obtain ⟨rfl,rfl,rfl,rfl⟩ := new_entry h (fun h => ne ⟨h,v⟩)
    exact (f _ v (by simp only [row,π₀_pair,π₁_pair])).elim
  simp only [entry,bans,record,π₁_pair]
  exact (attached _ _ _ _).mpr (.inr rfl)

def Light (V : ZFCModel.{0}) (G : Set V.obj) (x k : V.obj) :=
  ∃ p ∈ G, bit V (grid V p) x k V.one

def Lit (V : ZFCModel.{0}) (G : Set V.obj) (n m x y : V.obj) :=
  ∃ p ∈ G, ∃ k l, entry V (opens V p) n m k l ∧ Light V G x k ∧ Light V G y l

theorem dark (g : Generic s.order G) (a : p ∈ G) (b : bit V (grid V p) x k V.empty) :
    ¬Light V G x k := by
  rintro ⟨q,hq,w⟩
  obtain ⟨r,_,d,e⟩ := g.directed _ a _ hq
  obtain ⟨_,_,_,m⟩ := d.1.1.2.1
  exact (two_tags V).2.2 ((map_at m (d.2.2.1 _ b)).symm.trans (map_at m (e.2.2.1 _ w)))

theorem trace (g : Generic s.order G) (hx : V.mem x V.omegaTwo) (hy : V.mem y V.omegaTwo)
    (ok : Tail.Book.Safe s.order (s.pages.sheet x y)) (hn : V.mem n V.omega) :
    (∃ m, V.mem m V.omega ∧ ¬ Lit V G n m x y) ↔
      ∃ p ∈ G, V.atPair (s.pages.sheet x y) n p := by
  constructor
  · rintro ⟨m,hm,b⟩
    have test : DP (singleC V) (fun p => entry V (bans V p) n m x y ∨ Covers V n m x y p) := by
      unfold Covers; cells1634
    obtain ⟨o,ho⟩ := g.nonempty
    obtain ⟨p,hp,h⟩ := g.meet_below ho (ground_decides s.coded_size.1 g test) (by
      intro r d
      by_cases l : entry V (bans V r) n m x y
      · exact ⟨_,self d.1,.inl l⟩
      obtain ⟨_,e,f⟩ := cover d.1 hn hm hx hy l
      exact ⟨_,e,.inr f⟩)
    rcases h with h|⟨_,_,l,u,v⟩
    · obtain ⟨q,k,e⟩ := (g.valid _ hp).2.1 _ _ _ _ h
      exact ⟨_,g.weaker _ hp _ ⟨g.valid _ hp,ok _ _ k,e⟩,k⟩
    exact (b ⟨_,hp,_,_,l,⟨_,hp,u⟩,_,hp,v⟩).elim
  rintro ⟨p,hp,t⟩
  have test : DP (singleC V) (fun q => ∃ m, V.mem m V.omega ∧ entry V (bans V q) n m x y) :=
    by cells1634
  obtain ⟨q,hq,m,hm,w⟩ := g.meet_below hp (ground_decides s.coded_size.1 g test)
    (fun _ h => forbid h.1 hn hx hy t h.2.2)
  refine ⟨_,hm,?_⟩
  rintro ⟨r,hr,k,l,i,j,u⟩
  obtain ⟨z,hz,d,e⟩ := g.directed _ hq _ hr
  exact ((g.valid _ hz).2.2 _ _ _ _ _ _ (d.2.2.2.2 _ w) (e.2.2.2.1 _ i)).elim
    (fun a => dark g hz a j) (fun a => dark g hz a u)

end System
end Glass
end
end IU1634.Native
