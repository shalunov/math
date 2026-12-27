import History824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

def track (U : M.obj) (a k : O M) := Holds M U (pair h a k)
def out (U : M.obj) (k : O M) := track h U (two h) k
def decoded (V : M.obj) (a : O M) (x : M.obj) :=
  ∀ k, track h V a k ↔ onBit M x k

/-- A copy of a payoff circuit with both input tracks initially free. -/
def free (M : Sets.{u}) (p V : M.obj) := M.sub V M.omega ∧
  ∀ i : O M, gate M i →
    (Holds M V i ↔ ∀ j : O M, edge M p i.val j.val → ¬Holds M V j)

theorem extract (V : M.obj) (a : O M) : ∃ x, real M x ∧ decoded h V a x := by
  obtain ⟨A,_,c⟩ := sectionIn h a V
  obtain ⟨x,rx,e⟩ := h.characteristic (.mem 0 1) (fun _ => A)
  exact ⟨x,rx,fun k => (c k).symm.trans (e _ k.property).symm⟩

variable {V p x r : M.obj}
include h in
theorem release (v : Circuit.correct M p x r V) : free M p V := by
  refine ⟨v.1,?_⟩
  intro i g
  obtain ⟨a,k,rfl⟩ := decompose h i
  have ng := (gate_ok h a k).mp g
  have z : a ≠ zero h := fun e => ng (e.symm ▸
    (show M.mem (zero h).val M.two from h.zero_le (h.succ_nat h.zero_nat)))
  have o : a ≠ one h := fun e => ng (e.symm ▸
    (show M.mem (one h).val M.two from (h.succ_iff ..).mpr (.inl rfl)))
  rw [nor h (T := fun i j => edge M p i.val j.val) v (fun _ _ => Iff.rfl) a k z o]
  exact ⟨fun u j e b => u ⟨j,e,b⟩,fun u ⟨j,e,b⟩ => u j e b⟩

theorem restore (f : free M p V) (a : decoded h V (zero h) x) (b : decoded h V (one h) r) :
    Circuit.correct M p x r V := by
  refine ⟨f.1,?_⟩
  intro d k i e
  let l : O M := ⟨k,e.2.1⟩
  have oz : M.mem M.empty M.two := h.zero_le (h.succ_nat h.zero_nat)
  have oo : M.mem M.one M.two := (h.succ_iff ..).mpr (.inl rfl)
  have ne := h.zero_ne_one
  by_cases z : d = M.empty
  · subst d
    rw [Address.index_unique h e (Indexed.index h (zero h) l)]
    have t := a l
    change M.mem (pair h (zero h) l).val V ↔ M.app x k = M.one at t
    grind
  by_cases o : d = M.one
  · subst d
    rw [Address.index_unique h e (Indexed.index h (one h) l)]
    have t := b l
    change M.mem (pair h (one h) l).val V ↔ M.app r k = M.one at t
    grind
  have g : ¬M.mem d M.two := fun t => (h.bool_choice t).elim z o
  simp only [z,o,g,false_and,false_or,not_false_eq_true,true_and]
  refine (f.2 ⟨i,e.2.2.1⟩ ⟨d,k,e,g⟩).trans ?_
  exact ⟨fun t j ij s => t ⟨j,f.1 _ s⟩ ij s,fun t j => t j.val⟩

def copy (U : M.obj) (a : O M) (V : M.obj) :=
  M.sub V M.omega ∧ ∀ i, Holds M V i ↔ track h U a i

def bank (U X Y Z : M.obj) :=
  M.sub U M.omega ∧ copy h U (zero h) X ∧ copy h U (one h) Y ∧ copy h U (two h) Z

theorem unpack (U : M.obj) (su : M.sub U M.omega) : ∃ X Y Z, bank h U X Y Z := by
  obtain ⟨X,sx,a⟩ := sectionIn h (zero h) U
  obtain ⟨Y,sy,b⟩ := sectionIn h (one h) U
  obtain ⟨Z,sz,c⟩ := sectionIn h (two h) U
  exact ⟨X,Y,Z,su,⟨sx,a⟩,⟨sy,b⟩,sz,c⟩

theorem pack {X Y Z : M.obj} (sx : M.sub X M.omega) (sy : M.sub Y M.omega)
    (sz : M.sub Z M.omega) : ∃ U, bank h U X Y Z := by
  obtain ⟨U,su,e⟩ := bothSet h (Bad.tagSet h (zero h) (Layer.read_set h X))
    (bothSet h (Bad.tagSet h (one h) (Layer.read_set h Y)) (Bad.tagSet h (two h) (Layer.read_set h Z)))
  have u : ∀ a i, track h U a i ↔ (a = zero h ∧ Holds M X i) ∨
      (a = one h ∧ Holds M Y i) ∨ (a = two h ∧ Holds M Z i) :=
    fun a i => (e _).trans (or_congr (Layer.block_iff h _ _ _ _)
      (or_congr (Layer.block_iff h _ _ _ _) (Layer.block_iff h _ _ _ _)))
  have ne := numbers h
  refine ⟨U,su,⟨sx,?_⟩,⟨sy,?_⟩,sz,?_⟩ <;> intro i <;> rw [u] <;> grind
end Brief824.Game
