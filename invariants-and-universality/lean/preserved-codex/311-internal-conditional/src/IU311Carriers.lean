import IU311Objects
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

def Vector (M : Model.{u}) (n t : M.obj) : Prop :=
  On M n t ∧ ∀ i, M.mem i n → Xh M (read M t i)
def Input (M : Model.{u}) (n t : M.obj) : Prop :=
  On M n t ∧ Injects M n t ∧ ∀ i, M.mem i n → X M (read M t i)

def Inputs (M : Model.{u}) (n : M.obj) :=
  cut M (GraphBound M n (M.power (Cantor M))) (Input M n)

theorem mem_inputs (n t : M.obj) : M.mem t (Inputs M n) ↔ Input M n t := by
  have h : D (base M) (Input M n) := by unfold Input; obj311
  rw [Inputs, mem_cut _ h]
  exact ⟨And.right, fun u => ⟨graph_bound u.1 fun i hi =>
    (M.power_spec _ _).mpr (u.2.2 i hi).1.sub,u⟩⟩

def Family (M : Model.{u}) (I ar ops : M.obj) (answer : M.obj → Prop) : Prop :=
  M.Ordinal I ∧ On M I ar ∧ On M I ops ∧
  ∀ j, M.mem j I → M.mem (read M ar j) M.omega ∧
    On M (Inputs M (read M ar j)) (read M ops j) ∧
    ∀ t, Input M (read M ar j) t → answer (read M (read M ops j) t)

def Seen (M : Model.{u}) (n t x : M.obj) :=
  ∃ i, M.mem i n ∧ M.mem x (read M t i)
def Col (M : Model.{u}) (n t x c : M.obj) :=
  ∀ i, M.mem i c ↔ M.mem i n ∧ M.mem x (read M t i)
def Meet (M : Model.{u}) (n t d c : M.obj) :=
  ∀ i, M.mem i c ↔ M.mem i n ∧ ∀ x, M.mem x d → M.mem x (read M t i)
def Shape (M : Model.{u}) (n t c : M.obj) :=
  c = M.empty ∨ ∃ d, Small M d ∧ M.sub d (Cantor M) ∧ Meet M n t d c
def EqualShape (M : Model.{u}) (n t t' : M.obj) :=
  ∀ c, Shape M n t c ↔ Shape M n t' c

theorem small_empty (M : Model.{u}) : Small M M.empty := by
  refine ⟨0,M.empty,?_,fun i _ hi => (M.empty_spec i hi).elim,fun i hi => (M.empty_spec i hi).elim⟩
  intro t
  exact ⟨fun h => (M.empty_spec t h).elim,fun ⟨i,h,_⟩ => (M.empty_spec i h).elim⟩

theorem full_shape (n t : M.obj) : Shape M n t n :=
  .inr ⟨M.empty,small_empty M,fun i hi => (M.empty_spec i hi).elim,fun _ =>
    ⟨fun h => ⟨h,fun x hx => (M.empty_spec x hx).elim⟩,And.left⟩⟩

def tab (M : Model.{u}) (d : M.obj) (f : M.obj → M.obj) :=
  pick M.empty (fun g => On M d g ∧ ∀ i, M.mem i d → read M g i = f i)
theorem tab_spec (d : M.obj) {f : M.obj → M.obj} (h : V (base M) f) :
    On M d (tab M d f) ∧ ∀ i, M.mem i d → read M (tab M d f) i = f i := by
  obtain ⟨g,hg⟩ := map_exists d h
  have e : tab M d f = g := pick_spec hg fun _ hu =>
    On.ext hu.1 hg.1 fun i hi => (hu.2 i hi).trans (hg.2 i hi).symm
  rw [e]
  exact hg

def act (M : Model.{u}) (e n t : M.obj) :=
  tab M n (fun i => read M e (read M t i))
theorem act_spec (e n t : M.obj) :
    On M n (act M e n t) ∧
    ∀ i, M.mem i n → read M (act M e n t) i = read M e (read M t i) :=
  tab_spec _ (by fo)

def unary (M : Model.{u}) (s : M.obj) := tab M (1 : N M).v (fun _ => s)
theorem family_empty (M : Model.{u}) (A : M.obj → Prop) :
    Family M M.empty M.empty M.empty A := by
  have o : On M M.empty M.empty := fun t =>
    ⟨fun h => (M.empty_spec t h).elim,fun ⟨i,h,_⟩ => (M.empty_spec i h).elim⟩
  exact ⟨⟨fun i hi => (M.empty_spec i hi).elim,fun i hi => (M.empty_spec i hi).elim,
    fun i _ hi => (M.empty_spec i hi).elim⟩,o,o,fun i hi => (M.empty_spec i hi).elim⟩

/-- An internal open cylinder test on padded streams. A zero channel
reads the presence bit. The successor channel reads a bit if present. -/
def Digit (M : Model.{u}) (p : M.obj) (i j : N M) :=
  read M p i.v ≠ blank M ∧
    (j = 0 ∨ ∃ k : N M, j = S k ∧ M.mem k.v (read M p i.v))

def Prefix (M : Model.{u}) (n : N M) (p q : M.obj) :=
  ∀ i j : N M, i < n → j < n → (Digit M p i j ↔ Digit M q i j)

def OpenPads (M : Model.{u}) (U : M.obj) :=
  M.sub U (Pads M) ∧ ∀ p, M.mem p U → ∃ n : N M,
    ∀ q, Pad M q → Prefix M n p q → M.mem q U

/-- One internal countable well-founded diagram for every output bit.
Each node is open, a relative complement, or a countable union. -/
def BorelLift (M : Model.{u}) (e l : M.obj) :=
  On M (Pads M) l ∧
  (∀ p, Pad M p → Pad M (read M l p) ∧
    Ranges M (read M l p) (read M e (rangeOf M p))) ∧
  ∃ ranks nodes tag edge roots,
    On M M.omega tag ∧ On M M.omega edge ∧ On M M.omega roots ∧
    On M M.omega ranks ∧ On M M.omega nodes ∧
    (∀ i : N M, M.Ordinal (read M ranks i.v) ∧ M.sub (read M nodes i.v) (Pads M) ∧
      ((read M tag i.v = M.empty ∧ OpenPads M (read M nodes i.v)) ∨
       (∃ j : N M, read M tag i.v = (1 : N M).v ∧ read M edge i.v = j.v ∧
         M.mem (read M ranks j.v) (read M ranks i.v) ∧
         ∀ p, Pad M p → (M.mem p (read M nodes i.v) ↔ ¬ M.mem p (read M nodes j.v))) ∨
       ∃ children, read M tag i.v = (S (1 : N M)).v ∧ read M edge i.v = children ∧
         M.sub children M.omega ∧
         (∀ j, M.mem j children → M.mem (read M ranks j) (read M ranks i.v)) ∧
         ∀ p, Pad M p → (M.mem p (read M nodes i.v) ↔
           ∃ j, M.mem j children ∧ M.mem p (read M nodes j)))) ∧
    ∀ i j : N M, ∃ k : N M, read M roots (cp i j).v = k.v ∧ ∀ p, Pad M p →
      (Digit M (read M l p) i j ↔ M.mem p (read M nodes k.v))

def Copy (M : Model.{u}) (e l : M.obj) :=
  On M (SetsH M) e ∧ Injects M (SetsH M) e ∧ (∀ s, Xh M s → X M (read M e s)) ∧
  BorelLift M e l ∧ ∀ n t, M.mem n M.omega → Vector M n t →
    EqualShape M n t (act M e n t)

def OrdinalAnswers (M : Model.{u}) (I ar ord e : M.obj) :=
  ∀ j, M.mem j I → ∀ t u, Vector M (read M ar j) t → Vector M (read M ar j) u →
    Injects M (read M ar j) t → Injects M (read M ar j) u →
    EqualShape M (read M ar j) t u →
    read M (read M ord j) (act M e (read M ar j) t) =
    read M (read M ord j) (act M e (read M ar j) u)

def Ordinal311 (M : Model.{u}) :=
  ∀ I ar ord, Family M I ar ord M.Ordinal →
    ∃ e l, Copy M e l ∧ OrdinalAnswers M I ar ord e

end IU311Internal
