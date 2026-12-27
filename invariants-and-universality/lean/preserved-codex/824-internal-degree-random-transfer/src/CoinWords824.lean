import EventChoice824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {A B X Y f s t k u v b d : M.obj}
include h

theorem cons_length (nk : nat M k) (m : M.Map s k M.two) (r : cons M M.two s b t) :
    M.Map t (M.succ k) M.two := by
  obtain ⟨⟨n,nn,g⟩,z,q⟩ := r
  have e : n = M.succ k := by
    apply h.ext
    intro i
    by_cases ni : nat M i
    · rcases cases_nat h ni with rfl|⟨j,nj,rfl⟩
      · exact iff_of_true (h.fmap g z).1 (h.zero_le nk)
      · rw [h.step_le nk nj]
        exact ⟨fun a => (h.fmap m ((q _ nj _).mp (g.2 _ a).2)).1,
          fun a => (h.fmap g ((q _ nj _).mpr (m.2 _ a).2)).1⟩
    · exact iff_of_false (fun a => ni (h.lt_nat nn a)) (fun a => ni (h.lt_nat (h.succ_nat nk) a))
  exact e ▸ g

theorem cons_injection (nk : nat M k) (ms : M.Map s k M.two) (mu : M.Map u k M.two)
    (r : cons M M.two s b t) (q : cons M M.two u d t) : b = d ∧ s = u := by
  have m := cons_length h nk ms r
  refine ⟨(h.fmap m r.2.1).2.symm.trans (h.fmap m q.2.1).2,h.graph_ext ms mu ?_⟩
  intro i e
  have a := h.lt_nat nk e
  exact (h.fmap m ((r.2.2 i a _).mpr (ms.2 i e).2)).2.symm.trans
    (h.fmap m ((q.2.2 i a _).mpr (mu.2 i e).2)).2

def embeds (M : Sets.{u}) (A B : M.obj) := ∃ f, M.Map f A B ∧ M.InjOn f A

theorem embeds_of_le (e : M.Equinum A X) (p : M.Equinum B Y) (l : M.sub X Y) :
    embeds M A B := by
  obtain ⟨f,m,i,_⟩ := e
  obtain ⟨g,t,j,u⟩ := p
  let P := fun x y => M.mem y B ∧ M.app g y = M.app f x
  obtain ⟨r,d,q⟩ := h.tabulate (D := A) (Y := B) P
    (both (.mem 0 3) (someQ (both (cell 5 1 0) (cell 6 3 0))))
    (push B (push g fun _ => f)) (by
      intro x a y _
      simp only [both_ok,mem_ok,push,some_ok,cell_ok _ h,P]
      refine and_congr_right fun b => ?_
      exact ⟨fun ⟨_,e,v⟩ => (h.fmap t e).2.trans (h.fmap m v).2.symm,
        fun e => ⟨_,(t.2 y b).2,e.symm ▸ (m.2 x a).2⟩⟩) (by
      intro x a
      obtain ⟨y,b,e⟩ := u _ (l _ (m.2 x a).1)
      exact ⟨y,b,⟨b,e⟩,fun z h' => j _ _ h'.1 b (h'.2.trans e.symm)⟩)
  exact ⟨r,d,fun x y a b e => i _ _ a b
    ((q _ a).2.symm.trans ((congrArg (M.app g) e).trans (q _ b).2))⟩

theorem comparable (z : choice M) (A B : M.obj) : embeds M A B ∨ embeds M B A := by
  obtain ⟨X,a,e⟩ := z A
  obtain ⟨Y,b,f⟩ := z B
  rcases h.compare a b with rfl|v|v
  · exact .inl (embeds_of_le h e f fun _ => id)
  · exact .inl (embeds_of_le h e f (b.1 _ v))
  · exact .inr (embeds_of_le h f e (a.1 _ v))
end Brief824.Degree
