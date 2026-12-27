import BooleanRows824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {C Q V p T S L R : M.obj}
theorem boolean_unique (z : choice M) (t : classes M C Q V) (cp : code M p)
    (a : booleanGraph h Q p T S L) (b : booleanGraph h Q p T S R) : L = R := by
  apply h.graph_ext a.1 b.1
  obtain ⟨D,u⟩ := h.separation (neg (someQ (both (cell 2 1 0) (cell 3 1 0))))
    (push L fun _ => R) M.omega
  have e (i) : M.mem i D ↔ nat M i ∧ M.app L i ≠ M.app R i := by
    rw [u,neg_ok,some_ok]
    refine and_congr_right fun ni => not_congr ?_
    simp only [both_ok,cell_ok _ h,push]
    exact common_cell h a.1 b.1 ni ni
  intro i ni
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,v,m⟩ := cp.2 D (fun _ s => ((e _).mp s).1) (h.ne_empty ((e i).mpr ⟨ni,ne⟩))
  obtain ⟨nk,r⟩ := (e _).mp v
  obtain ⟨l,j,f⟩ := decompose h ⟨k,nk⟩
  apply r
  have eq : k = (pair h l j).val := congrArg Subtype.val f
  by_cases w : M.mem l.val M.two
  · rw [eq]
    rcases h.bool_choice w with t'|t'
    · rw [show l = zero h from Subtype.ext t',(a.2.1 j).1,(b.2.1 j).1]
    · rw [show l = one h from Subtype.ext t',(a.2.1 j).2,(b.2.1 j).2]
  have c : idx M l.val j.val k := eq.symm ▸ Indexed.index h l j
  refine class_ext h z t (a.1.2 _ nk).1 (b.1.2 _ nk).1 ?_
  intro X q
  rw [a.2.2 _ _ _ c w X q,b.2.2 _ _ _ c w X q]
  refine forall_congr' fun y => imp_congr_right fun ny => imp_congr_right fun s => ?_
  have o : M.app L y = M.app R y := Classical.byContradiction fun neq => m _ ((e _).mpr ⟨ny,neq⟩) s
  rw [o]

/-- Boolean interpretation defined by the input names and gate equations
alone. All choices of Borel readings give the same quotient value. -/
theorem boolean_evaluation (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (t : classes M C Q V) (cp : code M p)
    (a : M.Map T M.omega Q) (b : M.Map S M.omega Q) :
    ∃ G, booleanGraph h Q p T S G ∧ (∀ H, booleanGraph h Q p T S H → H = G) ∧
    ∀ f g, namesReal M Q T f → namesReal M Q S g →
      ∃ A, nodeEvents M p f g A ∧ (∀ i, nat M i → M.app G i = M.app V (M.app A i)) ∧
        ∀ k : O M, interpretation M (fun x => eval M p (M.app f x) (M.app g x) k.val)
          (M.app G (pair h (two h) k).val) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,f',_⟩ := read_name h z d t a
  obtain ⟨_,_,_,_,_,_,_,_,_,g',_⟩ := read_name h z d t b
  obtain ⟨A,j⟩ := node_events h d cp f'.2.1 g'.2.1
  obtain ⟨G,u,_⟩ := boolean_rows h z d t cp f' g' j
  refine ⟨G,u,fun _ w => boolean_unique h z t cp w u,?_⟩
  intro f g x y
  obtain ⟨B,e⟩ := node_events h d cp x.2.1 y.2.1
  obtain ⟨F,w,o⟩ := boolean_rows h z d t cp x y e
  obtain rfl := boolean_unique h z t cp w u
  refine ⟨B,e,o,?_⟩
  intro k
  rw [o _ (pair h (two h) k).property]
  refine interpretation_of h z (t.2.2.1 _ (e.1.2 _ (pair h (two h) k).property)) ?_
  intro r rr
  obtain ⟨U,v,m⟩ := e.2 r rr
  exact (emitted h cp (Word.image x.2.1.1 rr) (Word.image y.2.1.1 rr) v k).trans
    (m _ (pair h (two h) k).property).symm
end Brief824.Degree
