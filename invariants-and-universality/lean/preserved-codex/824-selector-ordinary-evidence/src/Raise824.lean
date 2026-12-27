import Lower824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Layer
open Indexed UnionCode Approx
universe u
variable {M : Sets.{u}} (h : ZF M) {D F : System M} {T P B : Wire M}

theorem make {V : M.obj} (p : RelIn M P) (b : RelIn M B) :
    ∃ U, M.sub U M.omega ∧
      (∀ i, Holds M V i ↔ node h U (zero h) i) ∧
      (∀ i, node h U (one h) i ↔ ¬ node h U (zero h) i) ∧
      (∀ i, node h U (two h) i ↔ requiresAt P B (node h U (zero h)) i) ∧
      (∀ i, ¬ node h U (three h) i) := by
  have v := read_set h V
  obtain ⟨U,s,g⟩ := bothSet h (Bad.tagSet h (zero h) v)
    (bothSet h (Bad.tagSet h (one h) (disc h v))
      (Bad.tagSet h (two h) (req_set h (V := V) p b)))
  have atNode : ∀ a i, node h U a i ↔
      (a = zero h ∧ Holds M V i) ∨ (a = one h ∧ ¬Holds M V i) ∨
      (a = two h ∧ requiresAt P B (Holds M V) i) := fun a i => (g _).trans
    (or_congr (block_iff h _ _ _ _) (or_congr (block_iff h _ _ _ _) (block_iff h _ _ _ _)))
  have ne := numbers h
  have e : ∀ i, Holds M V i ↔ node h U (zero h) i := by
    intro i
    rw [atNode]
    grind
  have eq : Holds M V = node h U (zero h) := funext fun i => propext (e i)
  refine ⟨U,s,e,?_,?_,?_⟩
  · intro i
    rw [← eq,atNode]
    grind
  · intro i
    rw [← eq,atNode]
    grind
  · intro i
    rw [atNode]
    grind

theorem raise (l : layers h D F T P B) (p : RelIn M P) (b : RelIn M B)
    {V : M.obj} (s : sat D V) (u : cover T P B (Holds M V)) :
    ∃ U, sat F U := by
  obtain ⟨U,sub,a,o,w,t⟩ := make h (V := V) p b
  have eq : Holds M V = node h U (zero h) := funext fun i => propext (a i)
  rw [eq] at u
  have all : ∀ k i,
      (Holds M F.yes (pair h k i) → node h U k i) ∧
      (Holds M F.no (pair h k i) → ¬ node h U k i) ∧
      (∀ y, nat M y → M.atPair F.equal (pair h k i).val y → (node h U k i ↔ M.mem y U)) ∧
      (Holds M F.gates (pair h k i) → (node h U k i ↔ nor F U (pair h k i))) := by
    intro k i
    have row := s.2 _ i.property
    rw [l.2.2.2.1,l.2.2.2.2,l.1]
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨rfl,y⟩
      exact (a i).mp (row.1 y)
    · rintro (⟨rfl,n⟩|rfl)
      · exact fun z => row.2.1 n ((a i).mpr z)
      · exact t i
    · intro y ny
      change Arc M F.equal _ ⟨y,ny⟩ → (node h U k i ↔ Holds M U ⟨y,ny⟩)
      obtain ⟨c,j,e⟩ := decompose h ⟨y,ny⟩
      rw [e,l.2.2.1]
      rintro ⟨rfl,rfl,f⟩
      exact (a i).symm.trans ((row.2.2.1 _ j.property f).trans (a j))
    · rintro (⟨rfl,g⟩|rfl|rfl|rfl)
      · exact (a i).symm.trans ((row.2.2.2 g).trans (original h l a i).symm)
      · exact (o i).trans (opposite h l U i).symm
      · exact (w i).trans (word h l U o i).symm
      · obtain ⟨j,y,z⟩ := u i
        exact iff_of_false (t i) fun r => (missing h l U i).mp r ⟨j,y,(w j).mpr z⟩
  refine ⟨U,sub,?_⟩
  intro i ni
  obtain ⟨a',b',e⟩ := decompose h ⟨i,ni⟩
  have ie : i = (pair h a' b').val := congrArg Subtype.val e
  rw [ie]
  exact all a' b'

theorem sat_iff (l : layers h D F T P B) (p : RelIn M P) (b : RelIn M B) :
    (∃ U, sat F U) ↔ ∃ V, sat D V ∧ cover T P B (Holds M V) :=
  ⟨fun ⟨_,a⟩ => lower h l a,fun ⟨_,s,c⟩ => raise h l p b s c⟩
end Brief824.Layer
