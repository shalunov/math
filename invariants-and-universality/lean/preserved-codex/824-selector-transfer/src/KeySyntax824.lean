import Keys824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

def minimalF (W t n k o : Nat) := both (histF W t n k o)
  (.all (.imp (.mem 0 (k+1)) (neg (histF (W+1) (t+1) (n+1) 0 (o+1)))))

def keyF (W t i a o b : Nat) :=
  someQ (someQ (someQ (both (mapGraph (t+3) 2 (b+3))
    (both (minimalF (W+3) (t+3) 2 1 (o+3))
      (both (Syntax.index (a+3) 2 1 0) (Syntax.index (a+3) (o+3) 0 (i+3)))))))

include h
theorem minimal_ok (s : Nat → M.obj) (W t n k o : Nat)
    (g : M.Map (s t) (s n) M.two) (e : s o = M.one) :
    (minimalF W t n k o).holds M.mem s ↔ hist M (s W) (s t) (s n) (s k) := by
  have r : ∀ l, (∀ i, M.mem i (s n) → (M.atPair (s W) l i ↔ M.atPair (s t) i M.one)) ↔
      Run.pattern M (s W) (s n) l (s t) :=
    fun _ => forall_congr' fun i => imp_congr_right fun b => iff_congr Iff.rfl (h.cell_app g b _)
  simp only [minimalF,histF,both_ok,all_ok,imp_ok,neg_ok,mem_ok,equiv_ok,cell_ok _ h,push,e]
  exact and_congr (r _) (forall_congr' fun l => imp_congr Iff.rfl (not_congr (r l)))

theorem key_ok (s : Nat → M.obj) (W t i a o b : Nat)
    (z : s a = M.omega) (y : s o = M.one) (u : s b = M.two) :
    (keyF W t i a o b).holds M.mem s ↔
      ∃ j : O M, s i = j.val ∧ key h (s W) (s t) j := by
  have d : ∀ n k l, (both (mapGraph (t+3) 2 (b+3))
      (both (minimalF (W+3) (t+3) 2 1 (o+3))
        (both (Syntax.index (a+3) 2 1 0) (Syntax.index (a+3) (o+3) 0 (i+3))))).holds
        M.mem (push l (push k (push n s))) ↔
        M.Map (s t) n M.two ∧ hist M (s W) (s t) n k ∧ idx M n k l ∧ idx M M.one l (s i) := by
    intro n k l
    rw [both_ok,mapGraph_ok h]
    simp only [push,u]
    refine and_congr_right fun g => ?_
    let S := push l (push k (push n s))
    rw [both_ok,minimal_ok h S (W+3) (t+3) 2 1 (o+3) g y,both_ok,
      index_ok h S (a+3) 2 1 0 z,index_ok h S (a+3) (o+3) 0 (i+3) z]
    simp only [S,push,y]
  simp only [keyF,some_ok,d]
  constructor
  · rintro ⟨n,k,l,u',v,e,r⟩
    let n' : O M := ⟨n,e.1⟩
    let k' : O M := ⟨k,e.2.1⟩
    have l' := Address.index_unique h e (Indexed.index h n' k')
    rw [l'] at r
    exact ⟨_,Address.index_unique h r (Indexed.index h (one h) (pair h n' k')),n',k',u',v,rfl⟩
  · rintro ⟨_,a',n,k,g,v,rfl⟩
    rw [a']
    exact ⟨_,_,_,g,v,Indexed.index h n k,Indexed.index h (one h) (pair h n k)⟩
end Brief824.Game
