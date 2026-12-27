import FreeInputs824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

noncomputable def port (a b i : O M) := pair h a (pair h b i)
def tied (a b : O M) : Wire M := liftEdge h (zero h) a (liftEdge h (one h) b Eq)
def shared : Wire M := fun i j =>
  tied h (one h) (zero h) i j ∨ tied h (one h) (one h) i j ∨
  tied h (two h) (zero h) i j ∨ tied h (two h) (one h) i j

def active (a : O M) := a = zero h ∨ a = one h ∨ a = two h

def scheme (D : System M) (p q d : M.obj) :=
  (∀ i, ¬Holds M D.yes i ∧ ¬Holds M D.no i) ∧
  (∀ i j, Arc M D.equal i j ↔ shared h i j) ∧
  (∀ a i, Holds M D.gates (pair h a i) ↔ active h a ∧ gate M i) ∧
  (∀ a i b j, Arc M D.edges (pair h a i) (pair h b j) ↔
    (a = zero h ∧ b = zero h ∧ edge M p i.val j.val) ∨
    (a = one h ∧ b = one h ∧ edge M q i.val j.val) ∨
    (a = two h ∧ b = two h ∧ edge M d i.val j.val))

theorem ties_in (a b : O M) : RelIn M (tied h a b) :=
  tagged h _ _ (tagged h _ _ (diag h))

theorem tie_iff (a b i j : O M) :
    tied h a b i j ↔ ∃ k, i = port h (zero h) (one h) k ∧ j = port h a b k := by
  constructor
  · rintro ⟨_,rfl,_,rfl,k,rfl,l,rfl,rfl⟩
    exact ⟨k,rfl,rfl⟩
  · rintro ⟨k,rfl,rfl⟩
    exact ⟨_,rfl,_,rfl,k,rfl,k,rfl,rfl⟩

theorem scheme_exists {p q d : M.obj} (a : code M p) (b : code M q) (c : code M d) :
    ∃ D, scheme h D p q d := by
  have rel : RelIn M (shared h) := Indexed.union h (ties_in h _ _)
    (Indexed.union h (ties_in h _ _) (Indexed.union h (ties_in h _ _) (ties_in h _ _)))
  obtain ⟨L,l⟩ := rel
  obtain ⟨E,_,e⟩ := readCode h a
  obtain ⟨F,_,f⟩ := readCode h b
  obtain ⟨G,_,g⟩ := readCode h c
  obtain ⟨T,t⟩ := Indexed.union h (tagged h (zero h) (zero h) (raw E))
    (Indexed.union h (tagged h (one h) (one h) (raw F)) (tagged h (two h) (two h) (raw G)))
  obtain ⟨_,A,hA⟩ := Circuit.labels_exist h a.1 a.1
  have mask : SetIn M (gate M) := by
    obtain ⟨B,sub,o⟩ := Layer.read_set h A
    exact ⟨B,sub,fun i => (o i).trans (hA.2 i.val)⟩
  obtain ⟨U,_,u⟩ := bothSet h (Bad.tagSet h (zero h) mask)
    (bothSet h (Bad.tagSet h (one h) mask) (Bad.tagSet h (two h) mask))
  refine ⟨⟨U,T,L,M.empty,M.empty⟩,fun i => ⟨h.empty_spec _,h.empty_spec _⟩,l,?_,?_⟩
  · intro m i
    refine (u _).trans ((or_congr (Layer.block_iff h _ _ _ _)
      (or_congr (Layer.block_iff h _ _ _ _) (Layer.block_iff h _ _ _ _))).trans ?_)
    unfold active
    grind
  · intro m i n j
    refine (t _ _).trans ((or_congr (lift_iff h) (or_congr (lift_iff h) (lift_iff h))).trans ?_)
    rw [e i j,f i j,g i j]
end Brief824.Game
