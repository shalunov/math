import KW922G17

namespace InvariantsUniversality.Effective.KW922G29

open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17

noncomputable def recodeGraphPrefix (a : List ℕ) : List ℕ :=
  (List.range a.length).map fun j =>
    let v := a.getD j 0
    if j.unpair.1 = 0 then splitIndex v else v

theorem recodeGraphPrefix_pr : Primrec recodeGraphPrefix := by
  have v : Primrec (fun p : List ℕ × ℕ => p.1.getD p.2 0) :=
    (Primrec.list_getD 0).comp Primrec.fst Primrec.snd
  have h : PrimrecPred (fun p : List ℕ × ℕ => p.2.unpair.1 = 0) :=
    Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const 0)
  exact Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
    (Primrec₂.mk (Primrec.ite h (splitIndex_pr.comp v) v))

theorem recodeGraphPrefix_cut (n : ℕ) (u z : ℕ → ℕ) (m : ℕ) :
    recodeGraphPrefix (cut (tape n u z) m) = cut (tape (splitIndex n) u z) m := by
  simp only [recodeGraphPrefix, cut, List.length_map, List.length_range]
  apply List.map_congr_left
  intro j hj
  have h : j < ((List.range m).map (tape n u z)).length := by
    simpa using List.mem_range.mp hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some,
    List.getElem_map, List.getElem_range]
  unfold tape join
  cases j.unpair.1 with
  | zero => rfl
  | succ i => cases i <;> rfl

noncomputable def graphAcceptCheck : List ℕ → Bool :=
  acceptCheck ∘ recodeGraphPrefix

theorem graphAcceptCheck_pr : Primrec graphAcceptCheck :=
  accept_pr.comp recodeGraphPrefix_pr

theorem graphReject_iff {n : ℕ} {q : Q} (h : GraphCode n (tags q)) :
    ∀ x, (∀ z, ∃ m, graphAcceptCheck (cut (tape n (flat x) z) m) = false) ↔ x ∉ D q := by
  intro x
  simp only [graphAcceptCheck, Function.comp_apply, recodeGraphPrefix_cut]
  exact (U_lightface (splitIndex n) x).2.symm.trans (U_iff (split_decodes h) x)

theorem graphAccept_iff {n : ℕ} {q : Q} (h : GraphCode n (tags q)) :
    ∀ x, (∃ z, ∀ m, graphAcceptCheck (cut (tape n (flat x) z) m) = true) ↔ x ∈ D q := by
  intro x
  simp only [graphAcceptCheck, Function.comp_apply, recodeGraphPrefix_cut, ← accept_prefix]
  exact accepts_iff (split_decodes h) x

end InvariantsUniversality.Effective.KW922G29
