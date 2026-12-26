import IUBadForestHyper
import IUBadForestGlue
import IUBadForestAlice
import IUBadForestBob
import IUGameParam

/-! The first player cannot win in all branches. After restriction to
one cylinder the second player wins generically for a common label.
A flip with this label keeps both endpoints in the cylinder, and parallel
play produces the required monochromatic edge. -/
namespace IUA11.Shift
open Game Set Filter

theorem bob_pair {c : Vertex → I} {i : I} {x y : X} (hx : Rich x) (hy : Rich y)
    (e : Along i x y) (p : victory 1 c x i) (q : victory 1 c y i) :
    ∃ f : Vertex, c f = i ∧ c (shift i f) = i := by
  obtain ⟨m,hm⟩ := e.chosen
  obtain ⟨n,hn⟩ := e.symm.chosen
  obtain ⟨s,hs⟩ := p
  obtain ⟨t,ht⟩ := q
  obtain ⟨z,hz⟩ := bob_stream i (fun d => if d then n else m) (fun d => if d then t else s)
  have he : shift i (build hx (input i (z false))) = build hy (input i (z true)) := by
    refine glue hx hy i _ _ ?_ ?_ (hz false).2.2 (hz true).2.2
    · rw [(hz false).2.1]
      exact hm
    rw [(hz true).2.1]
    exact hn
  refine ⟨build hx (input i (z false)),?_,?_⟩
  · by_contra h
    exact one_ne_zero ((hs _ (hz false).1).mp ((payoff_iff hx c i _).mpr h))
  rw [he]
  by_contra h
  exact one_ne_zero ((ht _ (hz true).1).mp ((payoff_iff hy c i _).mpr h))

theorem generic_bob {c : Vertex → I} (h : ∀ i, GenericWinner (payoff c i)) :
    ∃ i : I, ∃ y : X, ∃ n, ∀ᶠ z in residual X,
      z ∈ PiNat.cylinder y n → victory 1 c z i := by
  by_contra hn
  have aux (F : Finset I) : ∃ y : X, ∃ n, ∀ᶠ z in residual X,
      z ∈ PiNat.cylinder y n → ∀ i ∈ F, victory 0 c z i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨seed 0,0,Eventually.of_forall fun _ _ _ h' => (Finset.notMem_empty _ h').elim⟩
    | @insert i F _ ih =>
      obtain ⟨y,n,hy⟩ := ih
      obtain ⟨x,m,p,hs,hp,hw⟩ := h i y n
      rcases hp with rfl | rfl
      · refine ⟨x,m,?_⟩
        filter_upwards [hy,hw] with z hz hw hzm j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hw hzm
        exact hz (hs hzm) j hj
      exact (hn ⟨i,x,m,hw⟩).elim
  obtain ⟨y,n,hy⟩ := aux Finset.univ
  obtain ⟨z,hz,rich,hw⟩ := res_exists (rich_res.and hy) y n
  exact no_all_alice rich (fun i => hw hz i (Finset.mem_univ _))

theorem conflict {c : Vertex → I} (_mc : Measurable c)
    (h : ∀ i, GenericWinner (payoff c i)) :
    ∃ (i : I) (f : Vertex), c f = i ∧ c (shift i f) = i := by
  obtain ⟨i,y,k,hw⟩ := generic_bob h
  obtain ⟨n,hi,hs⟩ := ready_sub y k i
  obtain ⟨x,hx,hr,h1,h2⟩ := res_exists (rich_res.and (hw.and (toggle_res n hw))) (seed n) n
  have e : Along i x (toggle n x) := ⟨n,⟨hi,hx⟩,rfl⟩
  have hx' : toggle n x ∈ PiNat.cylinder (seed n) n := by
    refine PiNat.mem_cylinder_iff.mpr fun j hj => ?_
    exact (toggle_other hj.ne _).trans (PiNat.mem_cylinder_iff.mp hx j hj)
  exact ⟨i,bob_pair hr (hr.toggle n) e (h1 (hs hx)) (h2 (hs hx'))⟩

end IUA11.Shift
