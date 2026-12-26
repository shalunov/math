import IU632Orbit

/-! The equality-pattern relation on adjacent-distinct ternary words is
precisely tail equivalence up to one fixed permutation of the alphabet. -/
noncomputable section
namespace IU823FO.TraceP
open Classical
universe u
variable {M : Model.{u}} {x y z a b c : N M} {p q : Fn M}

/-- The three images of 0, 1 and 2, in order. -/
inductive Six {M : Model.{u}} : N M → N M → N M → Prop
  | abc : Six 0 1 (S 1)
  | acb : Six 0 (S 1) 1
  | bac : Six 1 0 (S 1)
  | bca : Six 1 (S 1) 0
  | cab : Six (S 1) 0 1
  | cba : Six (S 1) 1 0

def permute (a b c i : N M) := if i = 0 then a else if i = 1 then b else c

theorem permute_inside (a b c : N M) : Inside (permute a b c) := by
  apply graph_exists; unfold permute; fd

def S3Tail (p q : Fn M) := ∃ r s a b c, Six a b c ∧
  ∀ i, q (plus s i) = permute a b c (p (plus r i))

private def Trit (x : N M) := x = 0 ∨ x = 1 ∨ x = S 1
private theorem t21 : S (1 : N M) ≠ 1 := (ne_of_lt (next _)).symm

private theorem complete_pair (hx : Trit x) (hy : Trit y) (u : x ≠ y) : ∃ z, Six x y z := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · exact (u rfl).elim
  · exact ⟨_,.abc⟩
  · exact ⟨_,.acb⟩
  · exact ⟨_,.bac⟩
  · exact (u rfl).elim
  · exact ⟨_,.bca⟩
  · exact ⟨_,.cab⟩
  · exact ⟨_,.cba⟩
  · exact (u rfl).elim

private theorem third (h : Six a b c) (hx : Trit x) (ha : x ≠ a) (hb : x ≠ b) : x = c := by
  cases h <;> rcases hx with rfl|rfl|rfl <;>
    first | rfl | exact (ha rfl).elim | exact (hb rfl).elim

private theorem reflect (h : Six a b c) (hx : Trit x) (hy : Trit y)
    (e : permute a b c x = permute a b c y) : x = y := by
  have ne : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    cases h <;> simp [nz,Ne.symm nz,sn,Ne.symm (sn _),t21,Ne.symm t21]
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | rfl | simp [permute,nz,sn,t21,ne.1,ne.1.symm,ne.2.1,ne.2.1.symm,
      ne.2.2,ne.2.2.symm] at e

/-- Send the two source anchors to the target anchors and use c elsewhere. -/
private def rename (x y a b c i : N M) :=
  if i = x then a else if i = y then b else c

private theorem reindex (h : Six x y z) (k : Six a b c) :
    Six (rename x y a b c 0) (rename x y a b c 1) (rename x y a b c (S 1)) := by
  cases h <;> simp [rename,nz,Ne.symm nz,sn,Ne.symm (sn _),t21,Ne.symm t21] <;>
    cases k <;> constructor

private theorem plus_one (r : N M) : plus r 1 = S r := by
  change plus r (S 0) = _
  rw [ps,p0]

theorem F_iff_S3Tail (hp : Admissible p) (hq : Admissible q) : F p q ↔ S3Tail p q := by
  constructor
  · rintro ⟨r,s,h⟩
    obtain ⟨z,hz⟩ := complete_pair (hp.1 r) (hp.1 (S r)) (hp.2 r)
    obtain ⟨c,hc⟩ := complete_pair (hq.1 s) (hq.1 (S s)) (hq.2 s)
    let f := rename (p r) (p (S r)) (q s) (q (S s)) c
    refine ⟨r,s,f 0,f 1,f (S 1),reindex hz hc,fun i => ?_⟩
    have h0 := h i 0
    have h1 := h i 1
    rw [p0,p0] at h0
    rw [plus_one,plus_one] at h1
    have e : q (plus s i) = f (p (plus r i)) := by
      unfold f rename
      split
      next u => exact h0.mp u
      next u =>
        split
        next v => exact h1.mp v
        next v => exact third hc (hq.1 _) (mt h0.mpr u) (mt h1.mpr v)
    rw [e]
    rcases hp.1 (plus r i) with u|u|u <;> rw [u] <;> simp [permute,nz,sn,t21]
  · rintro ⟨r,s,a,b,c,h,u⟩
    refine ⟨r,s,fun i j => ?_⟩
    rw [u i,u j]
    exact ⟨congrArg _,reflect h (hp.1 _) (hp.1 _)⟩



private theorem following {f : Fn M} (hf : Admissible f) (i j : N M)
    (e : f j ≠ f (S (S j))) :
    f i = f (S (S j)) ↔ f i ≠ f j ∧ f i ≠ f (S j) := by
  obtain ⟨c,hc⟩ := complete_pair (hf.1 j) (hf.1 (S j)) (hf.2 j)
  have last := third hc (hf.1 (S (S j))) e.symm (hf.2 (S j)).symm
  exact ⟨fun h => h.symm ▸ And.intro e.symm (hf.2 (S j)).symm,
    fun h => (third hc (hf.1 i) h.1 h.2).trans last.symm⟩

theorem F_iff_repeats (ip : Inside p) (iq : Inside q)
    (hp : Admissible p) (hq : Admissible q) :
    F p q ↔ ∃ r s, ∀ i, p (plus r i) = p (S (S (plus r i))) ↔
      q (plus s i) = q (S (S (plus s i))) := by
  constructor
  · rintro ⟨r,s,h⟩
    exact ⟨r,s,fun i => by simpa only [ps] using h i (S (S i))⟩
  rintro ⟨r,s,h⟩
  let ok := fun i j => p (plus r i) = p (plus r j) ↔ q (plus s i) = q (plus s j)
  have start (i) : ok i i ∧ ok i (S i) := by
    unfold ok
    rw [ps,ps]
    exact ⟨iff_of_true rfl rfl,iff_of_false (hp.2 _) (hq.2 _)⟩

  have go (i j) (le : i ≤ j) : ok i j ∧ ok i (S j) := by
    apply D.ind (r:=fun t => i ≤ t → ok i t ∧ ok i (S t)) _ _ _ j le
    · unfold ok
      rw [← ip.graph.fun_eq,← iq.graph.fun_eq]
      fd
    · intro a
      rw [anti a (zle _)]
      exact start _
    intro t ih k
    rcases k with k|k
    · rw [k]; exact start _
    obtain ⟨a,b⟩ := ih (ltS.mp k)
    refine ⟨b,?_⟩
    unfold ok at *
    simp only [ps] at b ⊢
    by_cases e : p (plus r t) = p (S (S (plus r t)))
    · rw [← e,← (h t).mp e]
      exact a
    · rw [following hp _ _ e,following hq _ _ (mt (h t).mpr e)]
      exact and_congr (not_congr a) (not_congr b)
  refine ⟨r,s,fun i j => ?_⟩
  rcases total i j with k|k
  · exact (go i j k).1
  · exact eq_comm.trans ((go j i (.inr k)).1.trans eq_comm)

end IU823FO.TraceP
