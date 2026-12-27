import IU885Emit
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open Column Machine
variable {p P K n m a b c d i j x y r X Y Z U V : M}


def Loaded (P X i j : M) := ∀ r, Regs r → Init j r → At P X i (num 1) r

def Matches (P X K i c : M) := ∃ a b r, IsOP a r c ∧ IsSucc a b ∧ At P X i b r ∧ edge r K ∅ₘ

theorem Compiles.step (l : Compiles X Y p P K) (h : Matches P X K i a)
    (k : Step p Y a b) (o : Config b) : Matches P X K i b := by
  obtain ⟨c,r,t,s,d,u,y,z,w,cr,ts,g,q,v⟩ := k
  obtain ⟨_,_,_,h,hb,a',ak⟩ := h
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp cr).symm.trans (op_spec.mp h))
  rw [succ_eq hb] at a'
  obtain ⟨_,_,ht,hs,ts'⟩ := o
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp ts).symm.trans (op_spec.mp ts'))
  refine ⟨_,_,_,ts,mem_succ _,?_⟩
  obtain ⟨z',l'⟩ := l.2 _ _ _ _ _ g
  rcases l' _ _ _ _ _ _ _ g (mem_succ _) (mem_succ _) (mem_succ _) with
    ⟨ne,f⟩|⟨e,f⟩
  · rcases v with ⟨j,rfl,_,v',ch⟩|⟨j,⟨j',rfl,rfl⟩|⟨rfl,_,v',ch⟩⟩|⟨j,_⟩
    · refine ⟨a'.step (next_nat ht) hs ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,
        f,q,.inl ⟨j,rfl,_,v',ch⟩⟩,ch.2 _ _ (Ne.symm z'.2.2) ak⟩
    · refine ⟨a'.step (next_nat ht) hs ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,
        f,q,.inr (.inl ⟨j,.inl ⟨j',rfl,rfl⟩⟩)⟩,ak⟩
    · refine ⟨a'.step (next_nat ht) hs ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,
        f,q,.inr (.inl ⟨j,.inr ⟨rfl,_,v',ch⟩⟩)⟩,ch.2 _ _ (Ne.symm z'.2.2) ak⟩
    exact (ne j).elim
  rcases v with ⟨j,_⟩|⟨j,_⟩|⟨_,rfl,⟨j,rfl⟩|⟨j,rfl⟩⟩
  · exact (num_ne (by decide : 2 < 4) (j.symm.trans e)).elim
  · exact (num_ne (by decide : 3 < 4) (j.symm.trans e)).elim
  · exact ⟨(f _ _ _ a' q ak).1 j,ak⟩
  exact ⟨(f _ _ _ a' q ak).2 j,ak⟩

theorem Compiles.trace {f : M} (l : Compiles X Y p P K) (s : Loaded P X i j)
    (t : Machine.Trace p Y j f n) (k : edge f n c) : Matches P X K i c := by
  have r : ∀ m, m ∈ₘ ωₘ → m ∈ₘ succ n → ∀ x, edge f m x → Matches P X K i x := by
    refine omega_induction (fun m => m ∈ₘ succ n → ∀ x, edge f m x → Matches P X K i x)
      (by iu884_formula) ?_ ?_
    · intro _ y hy
      obtain ⟨x,a,h,e,b⟩ := t.2.2.1
      obtain ⟨_,_,_,v,u⟩ := (Graph.typed t.graph h).2
      obtain ⟨_,rfl⟩ := op_inj ((op_spec.mp e).symm.trans (op_spec.mp u))
      rw [t.graph.2.2 _ _ _ hy h]
      exact ⟨_,_,_,e,mem_succ _,s _ v b,b.2 _ l.1.2.1 (Ne.symm l.1.2.2)⟩
    intro m _ ih mn y hy
    have h : m ∈ₘ n := by
      rcases (mem_succ _ _).mp mn with h|h
      · exact nat_trans _ t.1 _ h _ (successor_mem _)
      exact h ▸ successor_mem m
    have h' : m ∈ₘ succ n := (mem_succ _ _).mpr (.inl h)
    obtain ⟨x,hx⟩ := t.graph.2.1 _ h'
    exact l.step (ih h' _ hx) (t.2.2.2 _ _ _ _ h (mem_succ _) hx hy)
      (Graph.typed t.graph hy).2
  exact r _ t.1 (successor_mem _) _ k

theorem Bytecode.run (l : Bytecode X Y p P) (s : Loaded P X i j) (v : b ≠ num 4)
    (r : Runs p Y j b) : Runs P X i b := by
  obtain ⟨n,z,f,hn,o,q,h,m,c,a,r',j',y,w,e,u,d⟩ := r
  have t : Machine.Trace p Y j f n := ⟨hn,⟨_,o,q⟩,h,m⟩
  obtain ⟨K,l⟩ := l
  obtain ⟨_,_,_,k',p',f',_⟩ := l.trace s t e
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp u).symm.trans (op_spec.mp k'))
  rcases (l.2 _ _ _ _ _ d).2 _ _ _ _ _ _ _ d p' (mem_succ _) (mem_succ _) with ⟨_,a'⟩|⟨a',_⟩
  · exact f'.finish a'
  exact (v a').elim
