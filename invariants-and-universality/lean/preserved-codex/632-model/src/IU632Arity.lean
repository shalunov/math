import IU632ArityFinite

/-! Arithmetic classification of patterns using the model's own finite
ordinals. Occupied positions are counted by their internal order type. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO Classical
noncomputable section
universe u
variable {M : Model.{u}} {A B : M.obj} {n k : N M}
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem adjoin {i : M.obj} (e : Equinumerous M k.v A) (fresh : ¬ M.mem i A)
    (hb : ∀ x, M.mem x B ↔ M.mem x A ∨ x = i) : Equinumerous M (S k).v B := by
  obtain ⟨f,m,inj,onto⟩ := e.reads
  let F := fun x => if x = k.v then i else read M f x
  have d : V (base M) F := V.ite ((V.root M).eq (V.const k.v))
    (V.const i) ((V.const f).rd (V.root M))
  have old x (hx : M.mem x k.v) : F x = read M f x :=
    ite_eq_right (fun e => mem_irrefl M _ (e ▸ hx))
  have last : F k.v = i := ite_eq_left rfl
  apply Equinumerous.of_definable d
  · intro x hx
    apply (hb _).mpr
    rcases (mem_succ M _ _).mp hx with hx|rfl
    · exact .inl ((old x hx).symm ▸ m x hx)
    · exact .inr last
  · intro x y hx hy eq
    rcases (mem_succ M _ _).mp hx with hx|rfl <;>
      rcases (mem_succ M _ _).mp hy with hy|rfl
    · rw [old x hx,old y hy] at eq
      exact inj x y hx hy eq
    · rw [old x hx,last] at eq
      exact (fresh (eq ▸ m x hx)).elim
    · rw [last,old y hy] at eq
      exact (fresh (eq.symm ▸ m y hy)).elim
    · rfl
  · intro y hy
    rcases (hb y).mp hy with hy|rfl
    · obtain ⟨x,hx,rfl⟩ := onto y hy
      exact ⟨x,(mem_succ M _ _).mpr (.inl hx),old x hx⟩
    · exact ⟨k.v,next k,last⟩

private def Spare (n : N M) (A i : M.obj) := M.mem i n.v ∧ ¬ M.mem i A

private theorem spare (e : Equinumerous M k.v A) (s : sub M.mem A n.v) (lt : k < n) :
    ∃ i, Spare n A i := by
  apply Classical.byContradiction
  intro h
  have eq : A = n.v := M.ext _ _ fun i => ⟨s i,fun hi =>
    Classical.byContradiction fun hn => h ⟨i,hi,hn⟩⟩
  rw [eq] at e
  exact nlt (e.symm.bound (n:=k) (fun _ u => u)) lt

private theorem use_spare {i : M.obj} (e : Equinumerous M k.v A) (s : sub M.mem A n.v)
    (hi : Spare n A i) : ∃ B, Equinumerous M (S k).v B ∧ sub M.mem B n.v ∧
      ∀ x, Spare n B x ↔ Spare n A x ∧ i ≠ x := by
  obtain ⟨B,hB⟩ := sep n.v (M:=M) (p:=fun x => M.mem x A ∨ x = i) (by fo)
  have h x : M.mem x B ↔ M.mem x A ∨ x = i := by
    rw [hB]
    exact ⟨And.right,fun v => ⟨v.elim (s x) (fun a => a.symm ▸ hi.1),v⟩⟩
  refine ⟨B,adjoin e hi.2 h,fun x hx => ((hB x).mp hx).1,fun x => ?_⟩
  constructor
  · rintro ⟨hx,hn⟩
    exact ⟨⟨hx,fun a => hn ((h x).mpr (.inl a))⟩,fun a => hn ((h x).mpr (.inr a.symm))⟩
  · rintro ⟨⟨hx,hn⟩,ne⟩
    exact ⟨hx,fun h' => ((h x).mp h').elim hn (fun a => ne a.symm)⟩

private theorem three_spare (e : Equinumerous M k.v A) (s : sub M.mem A n.v) :
    (∃ i j l, Spare n A i ∧ Spare n A j ∧ Spare n A l ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l) ↔
      S (S (S k)) ≤ n := by
  constructor
  · rintro ⟨i,j,l,hi,hj,hl,a,b,c⟩
    obtain ⟨_,e₁,s₁,r₁⟩ := use_spare e s hi
    obtain ⟨_,e₂,s₂,r₂⟩ := use_spare e₁ s₁ ((r₁ j).mpr ⟨hj,a⟩)
    obtain ⟨_,e₃,s₃,_⟩ := use_spare e₂ s₂ ((r₂ l).mpr ⟨(r₁ l).mpr ⟨hl,b⟩,c⟩)
    exact e₃.bound s₃
  · intro h
    have lt₂ := Sle.mp h
    have lt₁ := trans (next _) lt₂
    obtain ⟨i,hi⟩ := spare e s (trans (next _) lt₁)
    obtain ⟨_,e₁,s₁,r₁⟩ := use_spare e s hi
    obtain ⟨j,hj⟩ := spare e₁ s₁ lt₁
    obtain ⟨_,e₂,s₂,r₂⟩ := use_spare e₁ s₁ hj
    obtain ⟨l,hl⟩ := spare e₂ s₂ lt₂
    obtain ⟨hjl,c⟩ := (r₂ l).mp hl
    obtain ⟨hl',b⟩ := (r₁ l).mp hjl
    obtain ⟨hj',a⟩ := (r₁ j).mp hj
    exact ⟨i,j,l,hi,hj',hl',a,b,c⟩

/-- The assigned positions and the set of actual ordinal values are
bijective by the reads of the original table. -/
private theorem occupied {n : N M} {κ t y : M.obj}
    (h : Pattern n κ t) (g : Tags n κ t y) :
    ∃ A, sub M.mem A n.v ∧ Equinumerous M A y ∧ ∀ i, Hole n κ t i ↔ Spare n A i := by
  obtain ⟨A,hA⟩ := sep n.v (M:=M) (p:=fun i => read M t i ≠ κ) (by fo)
  refine ⟨A,fun x hx => ((hA x).mp hx).1,?_,?_⟩
  · apply Equinumerous.of_definable ((V.const t).rd (V.root M))
    · intro i hi
      obtain ⟨hin,he⟩ := (hA i).mp hi
      exact (g _).mpr ⟨he,i,hin,rfl⟩
    · intro i j hi hj e
      obtain ⟨hin,he⟩ := (hA i).mp hi
      exact h.2 i j hin ((hA j).mp hj).1 he e
    · intro x hx
      obtain ⟨ne,i,hi,rfl⟩ := (g x).mp hx
      exact ⟨i,(hA i).mpr ⟨hi,ne⟩,rfl⟩
  · intro i
    constructor
    · exact fun a => ⟨a.1,fun k => ((hA i).mp k).2 a.2⟩
    · exact fun a => ⟨a.1,Classical.byContradiction fun k => a.2 ((hA i).mpr ⟨a.1,k⟩)⟩

theorem tags_size {n : N M} {κ t y : M.obj} (h : Pattern n κ t) (g : Tags n κ t y) :
    ∃ k : N M, Equinumerous M k.v y := by
  obtain ⟨_,s,e,_⟩ := occupied h g
  obtain ⟨β,hβ,u⟩ := ordertype (nat_ordinal n) s
  rcases hβ with rfl|m
  · exact ⟨n,u.trans e⟩
  · exact ⟨⟨β,nat_sub_omega n _ m⟩,u.trans e⟩

theorem pattern_arity {n k : N M} {κ t y : M.obj}
    (h : Pattern n κ t) (g : Tags n κ t y) (e : Equinumerous M k.v y) :
    k ≤ n ∧ (ThreeHoles n κ t ↔ S (S (S k)) ≤ n) := by
  obtain ⟨_,s,eq,holes⟩ := occupied h g
  have u := e.trans eq.symm
  refine ⟨u.bound s,?_⟩
  unfold ThreeHoles
  simp only [holes]
  exact three_spare u s

theorem pattern_of_size {n k : N M} {κ y : M.obj} (hk : M.Ordinal κ)
    (s : sub M.mem y κ) (l : k ≤ n) (e : Equinumerous M k.v y) :
    ∃ t, Pattern n κ t ∧ Tags n κ t y := by
  obtain ⟨f,m,inj,onto⟩ := e.reads
  let F := fun x => if M.mem x k.v then read M f x else κ
  have d : V (base M) F := V.ite ((V.root M).mem (V.const k.v))
    ((V.const f).rd (V.root M)) (V.const κ)
  have lim : M.mem κ (M.succ κ) := (mem_succ M _ _).mpr (.inr rfl)
  have typed (x) : M.mem (F x) (M.succ κ) := by
    unfold F
    split
    next hx => exact (ordinal_succ hk).1 κ lim _ (s _ (m _ hx))
    next => exact lim
  obtain ⟨t,ht,ap⟩ := graph_exists_on n.v (B:=fun x => M.mem x (M.succ κ)) d
    (fun x _ => typed x)
  have old x (hx : M.mem x k.v) : M.mem x n.v :=
    l.elim (fun eq => eq ▸ hx) (fun u => (nat_ordinal n).1 _ u _ hx)
  have before x (hx : M.mem x k.v) : read M t x = read M f x :=
    (read_spec ht (ap x (old x hx))).trans (ite_eq_left hx)
  have pos x (hx : M.mem x n.v) (ne : read M t x ≠ κ) : M.mem x k.v :=
    Classical.byContradiction fun hn => ne ((read_spec ht (ap x hx)).trans (ite_eq_right hn))
  refine ⟨t,⟨ht,?_⟩,?_⟩
  · intro i j hi hj ne eq
    have a := pos i hi ne
    have b := pos j hj (eq ▸ ne)
    rw [before i a,before j b] at eq
    exact inj i j a b eq
  · intro α
    constructor
    · intro hα
      obtain ⟨x,hx,e⟩ := onto _ hα
      exact ⟨fun eq => mem_irrefl M κ (eq ▸ s α hα),x,old x hx,(before x hx).trans e⟩
    · rintro ⟨ne,x,hx,rfl⟩
      have a := pos x hx ne
      rw [before x a]
      exact m x a

theorem size_positive {k : N M} {y : M.obj} (e : Equinumerous M k.v y) :
    y ≠ M.empty ↔ 0 < k := by
  obtain ⟨f,m,_,onto⟩ := e.reads
  constructor
  · intro hy
    obtain ⟨a,ha,_⟩ := M.foundation y hy
    obtain ⟨i,hi,_⟩ := onto a ha
    exact (zle k).resolve_left (fun e => M.empty_spec _ (e.symm ▸ hi))
  · exact fun hk eq => M.empty_spec _ (eq ▸ m _ hk)

theorem low_iff {n : N M} {κ y : M.obj} (hk : M.Ordinal κ) :
    Low n κ y ↔ sub M.mem y κ ∧
      ∃ k : N M, 0 < k ∧ S (S (S k)) ≤ n ∧ Equinumerous M k.v y := by
  constructor
  · rintro ⟨ne,t,h,g,three⟩
    obtain ⟨k,e⟩ := tags_size h g
    exact ⟨g.subset h,k,(size_positive e).mp ne,(pattern_arity h g e).2.mp three,e⟩
  · rintro ⟨s,k,z,l,e⟩
    have le := le_of_lt (trans (next _) (trans (next _) (Sle.mp l)))
    obtain ⟨t,h,g⟩ := pattern_of_size hk s le e
    exact ⟨(size_positive e).mpr z,t,h,g,(pattern_arity h g e).2.mpr l⟩

theorem high_iff {n k : N M} {κ t y : M.obj} (g : Tags n κ t y)
    (e : Equinumerous M k.v y) :
    High n κ t ↔ Pattern n κ t ∧ (k = n ∨ S k = n ∨ S (S k) = n) := by
  constructor
  · rintro ⟨p,hn⟩
    refine ⟨p,?_⟩
    obtain ⟨le,eq⟩ := pattern_arity p g e
    rcases le with r|lt
    · exact .inl r
    rcases Sle.mpr lt with r|lt
    · exact .inr (.inl r)
    exact .inr (.inr ((Sle.mpr lt).resolve_right (fun h => hn (eq.mpr (Sle.mpr h)))))
  · rintro ⟨p,h⟩
    have le : n ≤ S (S k) := by
      rcases h with rfl|rfl|rfl
      · exact .inr (trans (next _) (next _))
      · exact .inr (next _)
      · exact refl _
    exact ⟨p,fun holes => nlt le (Sle.mp ((pattern_arity p g e).2.mp holes))⟩

theorem no_low_three {κ y : M.obj} (hk : M.Ordinal κ) :
    ¬ Low (S (S (S (0 : N M)))) κ y := by
  intro h
  obtain ⟨_,_,z,l,_⟩ := (low_iff hk).mp h
  exact nlt l (ss.mpr (ss.mpr (ss.mpr z)))

end
end InvariantsUniversality.Chapter6.InternalJ
