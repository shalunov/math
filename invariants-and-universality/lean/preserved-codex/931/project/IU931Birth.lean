import IU931Diagrams

/-! Gluing at a previously fixed label and at a new label.
In the second case enlarge the column to include both finite configurations. -/
namespace InvariantsUniversality.ProductsAndOrbit931.Indexed
open Set Function HKLTerminal HKLFusion HKLColoring

universe u
variable {X : Type u} {d : Code X} {B : ℕ → ℕ → Set X} {n : ℕ}
    {p : Global n} {f g : ℕ → ℕ}

def linked (d : Code X) {n : ℕ} (p : Global n) (f : ℕ → ℕ) (B : ℕ → ℕ → Set X) : Prop :=
  ∃ (q : Global (n+1)) (g : ℕ → ℕ), OneStep p q ∧ agree d n f g ∧ live d (key d q g) B

abbrev heads (d : Code X) {n : ℕ} (p : Global n) (f : ℕ → ℕ) (B : ℕ → ℕ → Set X) :=
  HeadSet (diag d f) p ⊤ (region d n f B) false

theorem reindexed {l : Local (diag d f) n} (h : Admissible p ⊤ (region d n f B) l)
    (eq : agree d n f g) (active : ∀ v, d.vertex (l.vertex v) ∈ B (d.k n) (g (d.k n))) :
    Admissible p ⊤ (region d (n+1) g B) (reindex eq l) := by
  refine ⟨h.vertexPrefix,h.wirePrefix,h.oneClass,?_⟩
  intro v
  refine ⟨(h.live v).1, ?_⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
  · rw [← eq j hlt]
    exact (h.live v).2 j hlt
  · exact active v

theorem combine {l r : Local (diag d f) n}
    (hl : Admissible p ⊤ (region d n f B) l)
    (hr : Admissible p ⊤ (region d n f B) r)
    (eq : agree d n f g)
    (al : ∀ v, d.vertex (l.vertex v) ∈ B (d.k n) (g (d.k n)))
    (ar : ∀ v, d.vertex (r.vertex v) ∈ B (d.k n) (g (d.k n)))
    (ed : (d.vertex (l.vertex (cut (d.s n) n)),d.vertex (r.vertex (cut (d.s n) n))) ∈
      range (d.edge (d.k n) (g (d.k n)))) : linked d p f B := by
  let L : Bool → Local (diag d g) n := fun i => if i then reindex eq r else reindex eq l
  have ha : ∀ i, Admissible p ⊤ (region d (n+1) g B) (L i) := by
    intro i
    cases i
    · exact reindexed hl eq al
    · exact reindexed hr eq ar
  obtain ⟨z,hz⟩ := ed
  obtain ⟨q,t,step,ht,_⟩ := exists_synchronized_oneStep L ha z hz (by trivial)
  exact ⟨q,g,step,eq,original_live ht⟩

theorem bound_columns (mb : ∀ i, Monotone (B i)) {l : Local (diag d f) n}
    (hl : Admissible p ⊤ (region d n f B) l) :
    ∃ b, ∀ j ≥ b, ∀ v, d.vertex (l.vertex v) ∈ B (d.k n) j := by
  choose a h using fun v => (hl.live v).1 (d.k n)
  obtain ⟨b,hb⟩ := Finite.bddAbove_range a
  exact ⟨b,fun j hj v => mb _ ((hb (mem_range_self v)).trans hj) (h v)⟩

theorem old_edge (h : ¬ linked d p f B) {m : ℕ} (hm : m < n) (e : d.k m = d.k n) :
    RelIndependent (range (d.edge (d.k n) (f (d.k n)))) (heads d p f B) := by
  rintro _ ⟨l, hl, rfl⟩ _ ⟨r, hr, rfl⟩ edge
  apply h
  exact combine hl hr (g := f) (fun _ _ => rfl)
    (fun v => by rw [← e]; exact (hl.live v).2 m hm)
    (fun v => by rw [← e]; exact (hr.live v).2 m hm) edge

theorem new_edge (h : ¬ linked d p f B) (mb : ∀ i, Monotone (B i))
    (fresh : ∀ m < n, d.k m ≠ d.k n) (inc : ∀ i, Monotone (fun j => range (d.edge i j)))
    (j : ℕ) : RelIndependent (range (d.edge (d.k n) j)) (heads d p f B) := by
  classical
  rintro x ⟨l, hl, rfl⟩ y ⟨r, hr, rfl⟩ edge
  obtain ⟨b,hb⟩ := bound_columns mb hl
  obtain ⟨c,hc⟩ := bound_columns mb hr
  let u := max j (max b c)
  let g := update f (d.k n) u
  have eq : agree d n f g := fun m hm => (update_of_ne (fresh m hm) _ _).symm
  have gn : g (d.k n) = u := update_self _ _ _
  apply h
  apply combine hl hr eq
  · rw [gn]; exact hb _ (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [gn]; exact hc _ (le_trans (le_max_right _ _) (le_max_right _ _))
  · rw [gn]; exact inc _ (le_max_left _ _) edge

end InvariantsUniversality.ProductsAndOrbit931.Indexed
