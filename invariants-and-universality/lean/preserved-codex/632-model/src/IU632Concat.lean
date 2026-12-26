import IU632Prefix

open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Classical
theorem interval_mono {n : Fn M} (hn : Inside n) (h : ∀ i, n i < n (S i))
    {i j : N M} (e : i ≤ j) : n i ≤ n j := by
  apply D.ind (r:=fun k => i ≤ k → n i ≤ n k) _ _ _ j e
  · rw [← hn.graph.fun_eq]; fd
  · intro a
    rw [anti a (zle _)]
    exact refl _
  · intro k ih a
    rcases a with a|a
    · rw [a]; exact refl _
    · exact le_of_lt (llt (ih (ltS.mp a)) (h k))

theorem concatenate {n m u : Fn M} (hn : Inside n) (hm : Inside m) (hu : Inside u)
    (hnm : ∀ i, n i ≤ m i) (hmn : ∀ i, m i < n (S i)) (r : Real M) :
    ∃ x : Real M, ∀ i a, n i ≤ a → a < n (S i) →
      bit x a = if a < m i then bool (look (u i) a) else bit r i := by
  have h (i) := llt (hnm i) (hmn i)
  let atBit := fun a i => if a < m i then bool (look (u i) a) else bit r i
  let f : Fn M := fun a => pick 0 fun j =>
    ∃ i, n i ≤ a ∧ a < n (S i) ∧ j = atBit a i
  have hf : Inside f := by
    apply graph_exists
    unfold f atBit
    rw [← hn.graph.fun_eq,← hm.graph.fun_eq,← hu.graph.fun_eq,← (bitIn r).graph.fun_eq]
    apply Num.pick
    fw
  refine ⟨tape f,?_⟩
  intro i a l b
  have e : f a = atBit a i := by
    apply pick_spec (p:=fun j => ∃ t, n t ≤ a ∧ a < n (S t) ∧ j = atBit a t) ⟨i,l,b,rfl⟩
    rintro j ⟨t,s,u,rfl⟩
    have eq : t = i := anti
      ((total _ _).resolve_right fun w => nlt (ll (interval_mono hn h (Sle.mpr w)) s) b)
      ((total _ _).resolve_right fun w => nlt (ll (interval_mono hn h (Sle.mpr w)) l) u)
    rw [eq]
  rw [hf.bit_tape,e]
  unfold atBit
  split
  · exact bb _
  · exact bit_bool _ _

end InvariantsUniversality.Chapter6.InternalJ
