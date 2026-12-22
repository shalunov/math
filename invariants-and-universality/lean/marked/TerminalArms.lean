module

public import FiniteGluing

@[expose] public section

open Set

namespace InvariantsUniversality.HKLTerminal

/-- One matched new-edge witness puts the original global approximation
outside the terminal set. All other edge witnesses come from the two
synchronized child arrays. -/
theorem not_terminal_of_head_witness
    {X : Type*} {D : Diagram X} {n : ℕ} {p : Global n} {F : Setoid X} {Y : Set X}
    {x y : X} (hx : x ∈ HeadSet D p F Y false) (hy : y ∈ HeadSet D p F Y true)
    (hF : F x y) (z : Baire) (hz : D.edge n z = (x,y)) :
    ¬ Terminal D p F Y := by
  obtain ⟨l0,h0,hx⟩ := hx
  obtain ⟨l1,h1,hy⟩ := hy
  let L : Bool → Local D n := fun i => if i then l1 else l0
  have hL (i : Bool) : Admissible p F Y (L i) := by
    cases i
    · simpa [L] using h0
    · simpa [L] using h1
  have hz' : D.edge n z =
      (D.point ((L false).vertex (D.head n false)),D.point ((L true).vertex (D.head n true))) := by
    simpa [L,hx,hy] using hz
  have hF' : F (D.point ((L false).vertex (D.head n false))) (D.point ((L true).vertex (D.head n true))) := by
    simpa [L,hx,hy] using hF
  obtain ⟨q,l,hstep,hgood,_,_,_⟩ := exists_synchronized_oneStep L hL z hz' hF'
  exact fun h => h q hstep l hgood

/-- Lemma 6: at an even birth the two head words agree; if the decoder
has image G, terminality makes the head set independent for F ∩ G. -/
theorem terminal_even_heads_independent
    {X : Type*} {D : Diagram X} {n : ℕ} {p : Global n} {F : Setoid X} {Y : Set X}
    {G : Set (X × X)} (hhead : D.head n false = D.head n true)
    (hG : Set.range (D.edge n) = G) (ht : Terminal D p F Y) :
    ∀ x ∈ HeadSet D p F Y false, ∀ y ∈ HeadSet D p F Y false, F x y → (x,y) ∉ G := by
  intro x hx y hy hF hGxy
  have hy' : y ∈ HeadSet D p F Y true := by
    obtain ⟨l,hL,he⟩ := hy
    exact ⟨l,hL,hhead ▸ he⟩
  obtain ⟨z,hz⟩ : (x,y) ∈ Set.range (D.edge n) := hG.symm ▸ hGxy
  exact not_terminal_of_head_witness hx hy' hF z hz ht

/-- Lemma 8: at an odd birth the decoder has image E. An E-edge between
distinct head sets would automatically lie in the coarser F-class. -/
theorem terminal_odd_heads_discrete
    {X : Type*} {D : Diagram X} {n : ℕ} {p : Global n} {E F : Setoid X} {Y : Set X}
    (hEF : E ≤ F) (hE : Set.range (D.edge n) = {v | E v.1 v.2})
    (ht : Terminal D p F Y) :
    ∀ x ∈ HeadSet D p F Y false, ∀ y ∈ HeadSet D p F Y true, ¬ E x y := by
  intro x hx y hy he
  obtain ⟨z,hz⟩ : (x,y) ∈ Set.range (D.edge n) := hE.symm ▸ he
  exact not_terminal_of_head_witness hx hy (hEF he) z hz ht

theorem Admissible.weaken
    {X : Type*} {D : Diagram X} {n : ℕ} {p : Global n} {F F' : Setoid X} {Y Y' : Set X}
    {l : Local D n} (h : Admissible p F' Y' l) (hF : F' ≤ F) (hY : Y' ⊆ Y) :
    Admissible p F Y l :=
  ⟨h.vertexPrefix,h.wirePrefix,fun s t => hF (h.oneClass s t),fun s => hY (h.live s)⟩

/-- The operational conclusion of the two cuts in Miller Lemma 10. Even
terminal children have their head set removed from Y'. Odd terminal children
have their two head ranges separated by F'. This is propagation by one
literal global step; it is not an assumption of global stabilization. -/
theorem terminal_parent_of_pruned_terminal_children
    {X : Type*} {D : Diagram X} {n : ℕ} {p : Global n} {F F' : Setoid X} {Y Y' : Set X}
    (hF : F' ≤ F) (hY : Y' ⊆ Y)
    (hold : ∀ q : Global (n+1), OneStep p q → Terminal D q F Y)
    (hEven : (n+1) % 2 = 0 → ∀ q : Global (n+1), Terminal D q F Y →
      Disjoint (HeadSet D q F Y false) Y')
    (hOdd : (n+1) % 2 ≠ 0 → ∀ q : Global (n+1), Terminal D q F Y →
      ∀ x ∈ HeadSet D q F Y false, ∀ y ∈ HeadSet D q F Y true, ¬ F' x y) :
    Terminal D p F' Y' := by
  intro q hq l hl
  have hlo := hl.weaken hF hY
  have h0 : D.point (l.vertex (D.head (n+1) false)) ∈ HeadSet D q F Y false := ⟨l,hlo,rfl⟩
  have h1 : D.point (l.vertex (D.head (n+1) true)) ∈ HeadSet D q F Y true := ⟨l,hlo,rfl⟩
  by_cases he : (n+1) % 2 = 0
  · exact Set.disjoint_left.mp (hEven he q (hold q hq)) h0 (hl.live _)
  · exact hOdd he q (hold q hq) _ h0 _ h1 (hl.oneClass _ _)

/-- Restricting a next-level local approximation to a fixed last bit
recovers all the old local equations, literally on the inherited wires. -/
def Local.child {X : Type*} {D : Diagram X} {n : ℕ} (l : Local D (n+1)) (i : Bool) :
    Local D n where
  vertex w := l.vertex (snoc w i)
  wire u := l.wire (extendWire u i)
  edge_eq u := l.edge_eq (extendWire u i)

theorem Admissible.child_of_oneStep
    {X : Type*} {D : Diagram X} {n : ℕ} {p : Global n} {q : Global (n+1)} {F : Setoid X}
    {Y : Set X} {l : Local D (n+1)} (hl : Admissible q F Y l) (hpq : OneStep p q) (i : Bool) :
    Admissible p F Y (l.child i) :=
  ⟨fun s j => (hl.vertexPrefix (snoc s i) j.castSucc).trans (hpq.1 s i j),
    fun w j => (hl.wirePrefix (extendWire w i) j.castSucc).trans (hpq.2 w i j),
    fun s t => hl.oneClass (snoc s i) (snoc t i),
    fun s => hl.live (snoc s i)⟩

/-- Exact two-sided form of the one-step criterion: nonterminality means
a compatible pair of head values crosses the birth relation. -/
theorem not_terminal_iff_matching_head_edge
    {X : Type*} {D : Diagram X} {n : ℕ} {p : Global n} {F : Setoid X} {Y : Set X} :
    (¬ Terminal D p F Y) ↔
      ∃ x ∈ HeadSet D p F Y false, ∃ y ∈ HeadSet D p F Y true,
        F x y ∧ (x,y) ∈ Set.range (D.edge n) := by
  classical
  constructor
  · intro hn
    by_contra h
    apply hn
    intro q hstep l hl
    apply h
    let x := D.point ((l.child false).vertex (D.head n false))
    let y := D.point ((l.child true).vertex (D.head n true))
    refine ⟨x,⟨l.child false,hl.child_of_oneStep hstep false,rfl⟩,
      y,⟨l.child true,hl.child_of_oneStep hstep true,rfl⟩,?_,?_⟩
    · exact hl.oneClass (snoc (D.head n false) false) (snoc (D.head n true) true)
    · exact ⟨l.wire (root n),l.edge_eq (root n)⟩
  · rintro ⟨x,hx,y,hy,hF,z,hz⟩
    exact not_terminal_of_head_witness hx hy hF z hz

/-- Actual specialization to Miller's parity choice. No assumption on
analyticity is needed for this local gluing identity. -/
def Diagram.ofMiller {X : Type*} (point : Baire → X) (g e : Baire → X × X)
    (evenHead : (n : ℕ) → Word n) (oddHead : (n : ℕ) → Bool → Word n) : Diagram X :=
  ⟨fun n i => if n % 2 = 0 then evenHead n else oddHead n i, point,
    fun n => if n % 2 = 0 then g else e⟩

theorem terminal_miller_even
    {X : Type*} {point : Baire → X} {g e : Baire → X × X}
    {s : (n : ℕ) → Word n} {t : (n : ℕ) → Bool → Word n}
    {n : ℕ} (hn : n % 2 = 0) {p : Global n} {F : Setoid X} {Y : Set X}
    (ht : Terminal (Diagram.ofMiller point g e s t) p F Y) :
    ∀ x ∈ HeadSet (Diagram.ofMiller point g e s t) p F Y false,
      ∀ y ∈ HeadSet (Diagram.ofMiller point g e s t) p F Y false,
        F x y → (x,y) ∉ Set.range g :=
  terminal_even_heads_independent (by simp [Diagram.ofMiller,hn])
    (by simp [Diagram.ofMiller,hn]) ht

theorem terminal_miller_odd
    {X : Type*} {point : Baire → X} {g e : Baire → X × X}
    {s : (n : ℕ) → Word n} {t : (n : ℕ) → Bool → Word n}
    {n : ℕ} (hn : n % 2 ≠ 0) {p : Global n} {E F : Setoid X} {Y : Set X}
    (hEF : E ≤ F) (he : Set.range e = {v | E v.1 v.2})
    (ht : Terminal (Diagram.ofMiller point g e s t) p F Y) :
    ∀ x ∈ HeadSet (Diagram.ofMiller point g e s t) p F Y false,
      ∀ y ∈ HeadSet (Diagram.ofMiller point g e s t) p F Y true, ¬ E x y :=
  terminal_odd_heads_discrete hEF (by simpa [Diagram.ofMiller,hn] using he) ht

end InvariantsUniversality.HKLTerminal

end

