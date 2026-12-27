import Mixture824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Principal
variable {F G : Family M}
theorem paired (a : coded F) (b : coded G) :
    ∃ H, coded H ∧ (∀ c i, H c (pair h (zero h) i) ↔ F c i) ∧
      ∀ c i, H c (pair h (one h) i) ↔ G c i := by
  obtain ⟨L,s,v,g⟩ := a
  obtain ⟨R,t,w,r⟩ := b
  let H : Family M := fun c x => ∃ a i, x = pair h a i ∧
    ((a = zero h ∧ F c i) ∨ (a ≠ zero h ∧ G c i))
  have d := Game.stored2 h s t
  have valid' : valid (mix h L R) := ⟨(Game.valid2 h v w).1,mix_func h v w⟩
  have e : stored (mix h L R) := ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,choose_out h s t⟩
  have l : ∀ c i, H c (pair h (zero h) i) ↔ F c i := by
    intro c i
    simp only [H,pair_eq]
    grind
  have k : ∀ c i a, a ≠ zero h → (H c (pair h a i) ↔ G c i) := by
    intro c i a ne
    simp only [H,pair_eq]
    grind
  refine ⟨H,⟨_,e,valid',?_⟩,l,fun c i => k c i _ (Ne.symm (numbers h).1)⟩
  intro c U u x
  obtain ⟨⟨S,ls,p⟩,⟨T,rt,q⟩⟩ := mix_parts h u
  obtain ⟨z,i,rfl⟩ := decompose h x
  by_cases ne : z = zero h
  · subst z
    exact (p i).trans ((g _ _ ls i).trans (l _ _).symm)
  · rw [k _ _ _ ne,← r _ _ rt i,← q i]
    simp only [output,mix,mix_other h ne,mix_other h (Ne.symm (numbers h).1)]

include h
theorem conj (a : coded F) (b : coded G) : coded (fun c i => F c i ∧ G c i) := by
  obtain ⟨H,t,l,r⟩ := paired h a b
  refine recode (every h t (Indexed.union h (in_graph h (zero h)) (in_graph h (one h)))) ?_
  intro c i
  exact ⟨fun z => ⟨(l ..).mp (z _ (.inl rfl)),(r ..).mp (z _ (.inr rfl))⟩,
    fun ⟨u,w⟩ _ d => d.elim (fun e => e.symm ▸ (l ..).mpr u) (fun e => e.symm ▸ (r ..).mpr w)⟩

theorem disj (a : coded F) (b : coded G) : coded (fun c i => F c i ∨ G c i) := by
  refine recode (complement h (conj h (complement h a) (complement h b))) ?_
  intro c i
  exact (not_congr not_or.symm).trans Classical.not_not

theorem left_code : coded (left (M := M)) := by
  let L : Lists M := ⟨Eq,Game.blank M,Game.blank M,Game.blank M,Eq⟩
  have n := Game.blank_in h
  refine ⟨L,⟨diag h,n,n,n,diag h⟩,⟨?_,fun i => ⟨i,rfl,fun _ e => Eq.symm e⟩⟩,?_⟩
  · intro S s e
    obtain ⟨x,m⟩ := h.inhabited_of_ne e
    exact ⟨⟨x,s x m⟩,m,fun _ _ t => t.elim id id⟩
  · intro c U e i
    exact (any_eq (valAt c U) i).trans ((e.2 i).trans (by
      simp only [L,any_eq,any_none,or_false]))

theorem right_code : coded (right (M := M)) := by
  let L : Lists M := ⟨Game.blank M,Eq,Game.blank M,Game.blank M,Eq⟩
  have n := Game.blank_in h
  refine ⟨L,⟨n,diag h,n,n,diag h⟩,⟨?_,fun i => ⟨i,rfl,fun _ e => Eq.symm e⟩⟩,?_⟩
  · intro S s e
    obtain ⟨x,m⟩ := h.inhabited_of_ne e
    exact ⟨⟨x,s x m⟩,m,fun _ _ t => t.elim id id⟩
  · intro c U e i
    exact (any_eq (valAt c U) i).trans ((e.2 i).trans (by
      simp only [L,any_eq,any_none,false_or,or_false]))

theorem all_rel : RelIn M (fun _ _ => True) :=
  rel_by h _ (.eq 0 0) (fun _ => M.empty) (fun _ _ _ => iff_of_true rfl trivial)
theorem constant_rel (a : O M) : RelIn M (fun _ j => j = a) := by
  refine rel_by h _ (.eq 0 3) (fun _ => a.val) ?_
  intro i j _
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

theorem at_fixed (a : coded F) (k : O M) : coded (fun c _ => F c k) := by
  refine recode (some_of h a (constant_rel h k)) ?_
  intro c i
  simp [any]

theorem split_index (a : coded F) (e : ∀ c i k, F c (pair h i k) ↔ G c (pair h i k)) :
    coded G := by
  refine recode a ?_
  intro c x
  obtain ⟨i,k,rfl⟩ := decompose h x
  exact e c i k
end Brief824.Degree
