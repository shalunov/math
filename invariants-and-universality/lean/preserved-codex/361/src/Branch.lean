import Matched

/-! Branches and actual first-order isomorphisms. -/
namespace SingleRows
open FirstOrder
variable {L : Language.{0,0}} {M N : L.Structure ℕ} {s : Node} {f : ℕ → Node}

private theorem fill {u : List ℕ} {i : ℕ} (h : ∀ j < i, j ∈ u) :
    i ∈ mex u :: u := by
  rcases lt_trichotomy i (mex u) with hlt|he|hgt
  · exact List.mem_cons_of_mem _ (mem_of_lt_mex hlt)
  · exact List.mem_cons.mpr (Or.inl he)
  · exact (mex_notMem u (h _ hgt)).elim

/-- A numerical coverage bound, valid at every finite legal node. -/
theorem Schedule.covers (h : Schedule s) :
    (∀ i, 2*i < s.length → i ∈ s.map Prod.fst) ∧
    (∀ i, 2*i+1 < s.length → i ∈ s.map Prod.snd) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨l,r⟩ := ih h.1
    have next := h.2
    simp only [List.length_cons, List.map_cons]
    constructor
    · intro i hi
      by_cases old : 2*i < s.length
      · exact List.mem_cons_of_mem _ (l i old)
      rw [ite_eq_left (by omega)] at next
      rw [next]
      exact fill fun j hj => l j (by omega)
    · intro i hi
      by_cases old : 2*i+1 < s.length
      · exact List.mem_cons_of_mem _ (r i old)
      rw [ite_eq_right (by omega)] at next
      rw [next]
      exact fill fun j hj => r j (by omega)

/-- An infinite continuation may start at any finite node. -/
def Chain (M N : L.Structure ℕ) (f : ℕ → Node) : Prop :=
  ∀ n, Child M N (f (n+1)) (f n)

theorem Chain.legal (h : Chain M N f) (n : ℕ) : Legal M N (f n) := parent_legal (h n)

theorem Chain.mono (h : Chain M N f) {i j : ℕ} (le : i ≤ j) : f i ⊆ f j := by
  induction j, le using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ j _ ih =>
    obtain ⟨x,y,e⟩ := (h j).2
    rw [e]
    exact List.subset_cons_of_subset _ ih

theorem Chain.total (h : Chain M N f) :
    (∀ x, ∃ y n, (x,y) ∈ f n) ∧ (∀ y, ∃ x n, (x,y) ∈ f n) := by
  have len (n : ℕ) : n ≤ (f n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨x,y,e⟩ := (h n).2
      rw [e, List.length_cons]
      exact Nat.succ_le_succ ih
  constructor
  · intro x
    obtain ⟨⟨a,b⟩,m,e⟩ := List.mem_map.mp ((h.legal _).1.covers.1 x (len (2*x+1)))
    exact ⟨b,2*x+1,(show a = x from e) ▸ m⟩
  · intro y
    obtain ⟨⟨a,b⟩,m,e⟩ := List.mem_map.mp ((h.legal _).1.covers.2 y (len (2*y+2)))
    exact ⟨a,2*y+2,(show b = y from e) ▸ m⟩

theorem Chain.pair (h : Chain M N f) {x y a b i j : ℕ} (p : (x,y) ∈ f i) (q : (a,b) ∈ f j) :
    x = a ↔ y = b :=
  (h.legal (max i j)).2.pair (h.mono (le_max_left ..) p) (h.mono (le_max_right ..) q)

/-- Every finite family of graph entries occurs together at a finite stage. -/
theorem Chain.tuple (h : Chain M N f) {k : ℕ} (u v : Fin k → ℕ)
    (p : ∀ i, ∃ n, (u i,v i) ∈ f n) : ∃ n, ∀ i, (u i,v i) ∈ f n := by
  choose a ha using p
  exact ⟨Finset.univ.sup a, fun i => h.mono (Finset.le_sup (Finset.mem_univ i)) (ha i)⟩

abbrev perm (e : Iso M N) := @Language.Equiv.toEquiv L ℕ ℕ M N e

theorem Chain.realize (h : Chain M N f) :
    ∃ e : Iso M N, ∀ n, ∀ p ∈ f n, perm e p.1 = p.2 := by
  choose g hg using h.total.1
  have graph {n x y} (m : (x,y) ∈ f n) : g x = y := by
    obtain ⟨i,p⟩ := hg x
    exact (h.pair p m).mp rfl
  have inj : Function.Injective g := by
    intro x a e
    obtain ⟨i,p⟩ := hg x
    obtain ⟨j,q⟩ := hg a
    exact (h.pair p q).mpr e
  have surj : Function.Surjective g := by
    intro y
    obtain ⟨x,n,m⟩ := h.total.2 y
    exact ⟨x,graph m⟩
  refine ⟨@Language.Equiv.mk L ℕ ℕ M N (Equiv.ofBijective g ⟨inj,surj⟩) ?_ ?_, fun n p m => graph m⟩
  · intro k F u
    let a := @Language.Structure.funMap L ℕ M k F u
    let w : Fin (k+1) → ℕ := Fin.cons a u
    obtain ⟨n,m⟩ := h.tuple w (g ∘ w) (fun i => hg (w i))
    have eq := ((h.legal n).2 _ _ _ m).1 (.var 0) (.func F (fun i => .var i.succ))
    exact eq.mp rfl
  · intro k R u
    obtain ⟨n,m⟩ := h.tuple u (g ∘ u) (fun i => hg (u i))
    exact (((h.legal n).2 _ _ _ m).2 k R Language.Term.var).symm

def Fits (e : Iso M N) (s : Node) := ∀ p ∈ s, perm e p.1 = p.2

theorem Fits.cons {e : Iso M N} (h : Fits e s) {x y : ℕ} (eq : perm e x = y) :
    Fits e ((x,y)::s) := by
  intro p m
  rcases List.mem_cons.mp m with rfl|q
  · exact eq
  · exact h p q

theorem Fits.atomic {e : Iso M N} (h : Fits e s) : Atomic M N s := by
  intro k u v m
  have hv : v = perm e ∘ u := funext fun i => (h _ (m i)).symm
  subst v
  have tr (t : L.Term (Fin k)) : eval N (perm e ∘ u) t = perm e (eval M u t) := by
    induction t with
    | var => rfl
    | @func n F ts ih =>
      refine Eq.trans ?_ (@Language.Equiv.map_fun' L ℕ ℕ M N e n F (eval M u ∘ ts)).symm
      exact congrArg (@Language.Structure.funMap L ℕ N n F) (funext ih)
  constructor
  · intro t w
    rw [tr, tr, (perm e).injective.eq_iff]
  · intro n r t
    have ht : eval N (perm e ∘ u) ∘ t = perm e ∘ (eval M u ∘ t) := funext fun i => tr (t i)
    rw [ht]
    exact (@Language.Equiv.map_rel' L ℕ ℕ M N e n r (eval M u ∘ t)).symm

/-- The unique next move along a prescribed isomorphism. -/
noncomputable def advance (e : Iso M N) (s : Node) : Node :=
  if s.length % 2 = 0 then
    let x := mex (s.map Prod.fst)
    (x, perm e x) :: s
  else
    let y := mex (s.map Prod.snd)
    ((perm e).symm y, y) :: s

theorem Fits.advance_spec {e : Iso M N} (h : Fits e s) (hs : Schedule s) :
    Child M N (advance e s) s ∧ Fits e (advance e s) := by
  have l : Legal M N s := ⟨hs,h.atomic⟩
  unfold advance
  split
  · next he =>
      have fit := h.cons (x := mex (s.map Prod.fst)) rfl
      exact ⟨child_cons l fit.atomic (by simp [he]),fit⟩
  · next ho =>
      have fit := h.cons ((perm e).apply_symm_apply (mex (s.map Prod.snd)))
      exact ⟨child_cons l fit.atomic (by simp [ho]),fit⟩

theorem advance_unique {t : Node} {e : Iso M N} (c : Child M N t s) (fit : Fits e t) :
    t = advance e s := by
  obtain ⟨l,x,y,rfl⟩ := c
  have next := l.1.2
  have m : perm e x = y := fit _ List.mem_cons_self
  unfold advance
  split at next <;> rename_i he
  · rw [ite_eq_left he, ← m, next]
  · rw [ite_eq_right he, next, ← (perm e).symm_apply_apply x, m, next]

noncomputable def follow (e : Iso M N) (s : Node) : ℕ → Node
  | 0 => s
  | n+1 => advance e (follow e s n)

theorem Fits.follow_spec {e : Iso M N} (h : Fits e s) (hs : Schedule s) :
    Chain M N (follow e s) ∧ ∀ n, Fits e (follow e s n) := by
  have ok (n : ℕ) : Schedule (follow e s n) ∧ Fits e (follow e s n) := by
    induction n with
    | zero => exact ⟨hs,h⟩
    | succ n ih =>
      obtain ⟨c,m⟩ := ih.2.advance_spec ih.1
      exact ⟨c.1.1,m⟩
  exact ⟨fun n => ((ok n).2.advance_spec (ok n).1).1, fun n => (ok n).2⟩

theorem iso_branch (e : Iso M N) : Branch M N (follow e []) :=
  ⟨rfl, ((show Fits e [] by simp [Fits]).follow_spec trivial).1⟩

theorem branch_iso (h : Branch M N f) : ∃ e : Iso M N, f = follow e [] := by
  obtain ⟨e,fit⟩ := Chain.realize (M := M) (N := N) h.2
  refine ⟨e,funext fun n => ?_⟩
  induction n with
  | zero => exact h.1
  | succ n ih =>
    rw [advance_unique (h.2 n) (e := e) (fit _), ih]
    rfl

theorem branch_iff : (∃ f, Branch M N f) ↔ Nonempty (Iso M N) :=
  ⟨fun ⟨_,h⟩ => ⟨(branch_iso h).choose⟩, fun ⟨e⟩ => ⟨_,iso_branch e⟩⟩

theorem wf_iff : WellFounded (Child M N) ↔ ¬ Nonempty (Iso M N) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  exact ⟨fun hempty ⟨e⟩ => hempty.false ⟨_,(iso_branch e).2⟩,
    fun hn => ⟨fun f => hn ⟨(Chain.realize (M := M) (N := N) f.property).choose⟩⟩⟩

theorem continuation_iff (hs : Schedule s) :
    ¬ Acc (Child M N) s ↔ ∃ e : Iso M N, Fits e s := by
  rw [not_acc_iff_exists_descending_chain]
  constructor
  · rintro ⟨f,rfl,h⟩
    obtain ⟨e,fit⟩ := Chain.realize (M := M) (N := N) h
    exact ⟨e,fit 0⟩
  · rintro ⟨e,h⟩
    exact ⟨follow e s, rfl, (h.follow_spec hs).1⟩

theorem follow_injective :
    Function.Injective (fun e : Iso M N => follow e []) := by
  intro e d he
  have a := (show Fits e [] by simp [Fits]).follow_spec trivial
  have b := (show Fits d [] by simp [Fits]).follow_spec trivial
  have eq : perm e = perm d := by
    apply Equiv.ext
    intro x
    obtain ⟨y,n,h⟩ := a.1.total.1 x
    have p : perm e x = y := a.2 n _ h
    change follow e [] = follow d [] at he
    rw [he] at h
    exact p.trans (b.2 n _ h).symm
  cases e
  cases d
  unfold perm at eq
  cases eq
  rfl

noncomputable def isoEquivBranches (M N : L.Structure ℕ) :
    Iso M N ≃ {f // Branch M N f} :=
  Equiv.ofBijective (fun e => ⟨follow e [],iso_branch e⟩)
    ⟨fun _ _ h => follow_injective (congrArg Subtype.val h), by
      rintro ⟨f,h⟩
      obtain ⟨e,rfl⟩ := branch_iso h
      exact ⟨e,rfl⟩⟩

end SingleRows
