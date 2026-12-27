import Balls824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

open Syntax
variable {A a : M.obj}
include h
theorem hit_balls (wo : ∀ D, ∃ L, wellOrder M D L) (cq : code M q)
    (b : M.mem a A) (u : ∀ p, M.mem p A → code M p) :
    ∃ R, events M R ∧ (∀ j, nat M j → M.mem (M.app R j) A) ∧
      ∀ p, M.mem p A → ∀ k i, nat M k → nat M i → closeBit M q p k i →
        ∃ j, nat M j ∧ closeBit M q (M.app R j) k i := by
  obtain ⟨G,g⟩ := ball_graph h cq u
  let P := fun j p => M.atPair G j p ∨ (p = a ∧ ¬∃ l, M.atPair G j l)
  let L := fun j Y => ∀ p, M.mem p Y ↔ M.mem p A ∧ P j p
  let t := Formula.all (equiv (.mem 0 1) (both (.mem 0 4)
    (either (cell 5 3 0) (both (.eq 0 6) (neg (someQ (cell 6 4 0)))))))
  obtain ⟨T,m,e⟩ := h.tabulate (D:=M.omega) (Y:=M.power A) L t (push A (push G fun _ => a))
    (by
      intro j _ Y _
      simp only [L,t,P,all_ok,equiv_ok,mem_ok,both_ok,either_ok,cell_ok _ h,eq_ok,neg_ok,some_ok,push])
    (by
      intro j _
      obtain ⟨Y,y⟩ := h.separation
        (either (cell 1 2 0) (both (.eq 0 3) (neg (someQ (cell 2 3 0)))))
        (push G (push j fun _ => a)) A
      have l : L j Y := by
        intro p
        rw [y]
        simp only [P,either_ok,cell_ok _ h,both_ok,eq_ok,neg_ok,some_ok,push]
      exact ⟨_,(h.power_spec ..).mpr (fun _ r => ((l _).mp r).1),l,
        fun _ s => h.ext _ _ fun x => (s x).trans (l x).symm⟩)
  have at' : alternatives M T := by
    refine ⟨⟨_,m⟩,fun j nj => ⟨?_,fun _ r => u _ ((e _ nj _).mp r).1⟩⟩
    by_cases o : ∃ l, M.atPair G j l
    · obtain ⟨l,t'⟩ := o
      exact h.ne_empty ((e _ nj _).mpr ⟨((g ..).mp t').2.1,.inl t'⟩)
    exact h.ne_empty ((e _ nj _).mpr ⟨b,.inr ⟨rfl,o⟩⟩)
  obtain ⟨R,r,d⟩ := choose_events h at' wo
  refine ⟨_,r,fun j nj => ((e _ nj _).mp (d _ nj)).1,?_⟩
  intro p hp k i nk ni m'
  obtain ⟨j,jk⟩ := Address.index_total h nk ni
  have nj := jk.2.2.1
  have l := ((e _ nj _).mp (d _ nj)).2.resolve_right
    (fun a' => a'.2 ⟨_,(g ..).mpr ⟨nj,hp,k,i,jk,m'⟩⟩)
  obtain ⟨k',i',w,v⟩ := ((g ..).mp l).2.2
  obtain ⟨rfl,rfl⟩ := Address.unique h w jk
  exact ⟨_,nj,v⟩

theorem dense_rows (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (b : M.mem a A) (u : ∀ p, M.mem p A → code M p) :
    ∃ R, events M R ∧ (∀ j, nat M j → M.mem (M.app R j) A) ∧
      ∀ p, M.mem p A → ∀ k, nat M k → ∃ j, nat M j ∧
        affordable M k (fun x => ¬(event M p x ↔ event M (M.app R j) x)) := by
  obtain ⟨q,c,t⟩ := mask_bank h z
  obtain ⟨R,r,m,f⟩ := hit_balls h wo c b u
  refine ⟨_,r,m,?_⟩
  intro p hp k nk
  obtain ⟨i,ni,e⟩ := t p (u _ hp) _ (h.succ_nat nk)
  obtain ⟨j,nj,w⟩ := f p hp _ i (h.succ_nat nk) ni e
  obtain ⟨U,v,l⟩ := affordable_union h z nk e w
  refine ⟨j,nj,U,v,?_⟩
  intro x rx a'
  exact l _ rx (Classical.or_iff_not_imp_left.mpr fun y t' =>
    a' ((Classical.not_not.mp y).trans t'.symm))
end Brief824.Degree
