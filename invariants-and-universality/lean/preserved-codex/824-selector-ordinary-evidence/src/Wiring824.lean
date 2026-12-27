import Indexed824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
open IU16410
namespace Brief824.Indexed
universe u
variable {M : Sets.{u}}
abbrev Wire (M : Sets.{u}) := O M → O M → Prop

def WF (M : Sets.{u}) (E : Wire M) :=
  ∀ S, M.sub S M.omega → S ≠ M.empty → ∃ x, Holds M S x ∧ ∀ y, Holds M S y → ¬ E x y

def liftEdge (h : ZF M) (a b : O M) (P : Wire M) : Wire M :=
  fun i j => ∃ k, i = pair h a k ∧ ∃ l, j = pair h b l ∧ P k l

def layout (h : ZF M) (E T : Wire M) :=
  ∀ a i b j, T (pair h a i) (pair h b j) →
    (a = two h ∧ (b = three h ∨ b = four h)) ∨
    (a = three h ∧ b = four h ∧ i = j) ∨
    (a = four h ∧ ((b = zero h ∨ b = one h) ∨ ((b = three h ∨ b = four h) ∧ E i j)))

variable (h : ZF M)
theorem lift_iff {a b c d i j : O M} {P : Wire M} :
    liftEdge h a b P (pair h c i) (pair h d j) ↔ c = a ∧ d = b ∧ P i j := by
  constructor
  · rintro ⟨x,u,y,v,e⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp u
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp v
    exact ⟨rfl,rfl,e⟩
  · rintro ⟨rfl,rfl,e⟩
    exact ⟨_,rfl,_,rfl,e⟩

theorem wf_iff (E : M.obj) : WF M (Arc M E) ↔ Rank.wf M M.omega E := by
  constructor
  · intro w S sub ne
    obtain ⟨x,hx,top⟩ := w S sub ne
    exact ⟨x.val,hx,fun y hy => top ⟨y,sub y hy⟩ hy⟩
  · intro w S sub ne
    obtain ⟨x,hx,top⟩ := w S sub ne
    exact ⟨⟨x,sub x hx⟩,hx,fun y => top y.val⟩

theorem WF.congr {A B : Wire M} (u : WF M A) (e : ∀ i j, A i j ↔ B i j) : WF M B := by
  intro S sub ne
  obtain ⟨x,hx,m⟩ := u S sub ne
  exact ⟨x,hx,fun y hy p => m y hy ((e x y).mpr p)⟩

theorem WF.sub {A B : Wire M} (u : WF M A) (e : ∀ i j, B i j → A i j) : WF M B := by
  intro S sub ne
  obtain ⟨x,hx,m⟩ := u S sub ne
  exact ⟨x,hx,fun y hy p => m y hy (e x y p)⟩

include h
/-- Subdivision by two gates per old vertex, with new leaves and roots.
Only the projection of an internal subset is used in the minimality test. -/
theorem wf_layout {E T : Wire M} (wf : WF M E) (w : layout h E T) : WF M T := by
  intro S sub ne
  obtain ⟨z1,z2,z3,z4,o2,o3,o4,t3,t4,h34⟩ := numbers h
  by_cases stop : ∃ x : O M, Holds M S x ∧ ∀ y, Holds M S y → ¬ T x y
  · exact stop
  have child : ∀ x, Holds M S x → ∃ y, Holds M S y ∧ T x y :=
    fun x sx => Classical.byContradiction fun n => stop ⟨x,sx,fun y sy e => n ⟨y,sy,e⟩⟩
  have active : ∀ a i, Holds M S (pair h a i) → a = two h ∨ a = three h ∨ a = four h := by
    intro a i s
    obtain ⟨y,_,e⟩ := child _ s
    obtain ⟨b,j,rfl⟩ := decompose h y
    rcases w a i b j e with p | p | p
    · exact .inl p.1
    · exact .inr (.inl p.1)
    · exact .inr (.inr p.1)
  obtain ⟨U,un,u⟩ := bothSet h (sectionIn h (three h) S) (sectionIn h (four h) S)
  have une : U ≠ M.empty := by
    obtain ⟨t,ht⟩ := h.inhabited_of_ne ne
    let x : O M := ⟨t,sub t ht⟩
    have sx : Holds M S x := ht
    obtain ⟨a,i,e⟩ := decompose h x
    rw [e] at sx
    rcases active _ _ sx with rfl|rfl|rfl
    · obtain ⟨y,sy,ty⟩ := child _ sx
      obtain ⟨b,j,rfl⟩ := decompose h y
      have q := w _ _ _ _ ty
      have branches : b = three h ∨ b = four h := by grind
      rcases branches with rfl|rfl
      · exact h.ne_empty ((u _).mpr (.inl sy))
      · exact h.ne_empty ((u _).mpr (.inr sy))
    · exact h.ne_empty ((u _).mpr (.inl sx))
    · exact h.ne_empty ((u _).mpr (.inr sx))
  obtain ⟨i,hi,min⟩ := wf U un une
  have s4 : Holds M S (pair h (four h) i) := by
    rcases (u _).mp hi with s3|s4
    · obtain ⟨y,sy,ty⟩ := child _ s3
      obtain ⟨b,j,rfl⟩ := decompose h y
      have q := w _ _ _ _ ty
      have eq : b = four h ∧ i = j := by grind
      rw [eq.1,← eq.2] at sy
      exact sy
    · exact s4
  obtain ⟨y,sy,e⟩ := child _ s4
  obtain ⟨b,j,rfl⟩ := decompose h y
  have q := w _ _ _ _ e
  have act := active b j sy
  have desc : (b = three h ∨ b = four h) ∧ E i j := by grind
  apply False.elim
  apply min j _ desc.2
  apply (u j).mpr
  rcases desc.1 with rfl|rfl
  · exact .inl sy
  · exact .inr sy

theorem record {P : Wire M} (e : RelIn M P) (wf : WF M P) :
    ∃ p, code M p ∧ ∀ i j : O M, edge M p i.val j.val ↔ P i j := by
  obtain ⟨E,t⟩ := e
  obtain ⟨p,r,recE⟩ := h.encode E
  have w := (wf_iff E).mp (wf.congr fun i j => (t i j).symm)
  exact ⟨p,(code_record r recE).mpr w,fun i j =>
    (recE _ _ i.property j.property).symm.trans (t _ _)⟩

theorem readCode {p : M.obj} (hp : code M p) :
    ∃ E, WF M (Arc M E) ∧ ∀ i j : O M, edge M p i.val j.val ↔ Arc M E i j := by
  obtain ⟨E,e⟩ := h.graph_exists hp.1
  exact ⟨E,(wf_iff E).mpr ((code_record hp.1 e).mp hp),fun i j =>
    (e _ _ i.property j.property).symm⟩
end Brief824.Indexed
