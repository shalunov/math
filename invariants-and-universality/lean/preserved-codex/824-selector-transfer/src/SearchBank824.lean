import SearchSystem824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

def linked (U : M.obj) :=
  ∀ a b i, (a = one h ∨ a = two h) → (b = zero h ∨ b = one h) →
    (Holds M U (port h (zero h) (one h) i) ↔ Holds M U (port h a b i))

def constraints (U : M.obj) (D : System M) :=
  ∀ i j : O M, Arc M D.equal i j → (Holds M U i ↔ Holds M U j)

def equations (U : M.obj) (D : System M) :=
  ∀ a i, Holds M D.gates (pair h a i) →
    (track h U a i ↔ ∀ b j, Arc M D.edges (pair h a i) (pair h b j) → ¬track h U b j)

variable {D : System M} {p q d U X Y Z : M.obj} (s : scheme h D p q d)
include s
theorem link_iff : constraints U D ↔ linked h U := by
  constructor
  · intro t a b i ra rb
    refine t _ _ ((s.2.1 ..).mpr ?_)
    have e := (tie_iff h a b _ _).mpr (show ∃ j, port h (zero h) (one h) i =
        port h (zero h) (one h) j ∧ port h a b i = port h a b j from ⟨i,rfl,rfl⟩)
    unfold shared
    rcases ra with rfl|rfl <;> rcases rb with rfl|rfl <;> first
      | exact .inl e
      | exact .inr (.inl e)
      | exact .inr (.inr (.inl e))
      | exact .inr (.inr (.inr e))
  · intro t i j ij
    have v := (s.2.1 ..).mp ij
    simp only [shared,tie_iff] at v
    rcases v with ⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩ <;>
      apply t <;> first | exact .inl rfl | exact .inr rfl

theorem sat_iff (sub : M.sub U M.omega) : sat D U ↔ linked h U ∧ equations h U D := by
  rw [← link_iff h s]
  constructor
  · intro t
    exact ⟨fun i j e => (t.2 _ i.property).2.2.1 _ j.property e,fun a i g =>
      ((t.2 _ (pair h a i).property).2.2.2 g).trans
        ⟨fun v b j => v _ (pair h b j).property,fun v y ny => by
          obtain ⟨b,j,e⟩ := decompose h ⟨y,ny⟩
          rw [show y = (pair h b j).val from congrArg Subtype.val e]
          exact v b j⟩⟩
  · rintro ⟨t,v⟩
    refine ⟨sub,?_⟩
    intro x nx
    obtain ⟨a,i,e⟩ := decompose h ⟨x,nx⟩
    rw [show x = (pair h a i).val from congrArg Subtype.val e]
    refine ⟨fun m => False.elim ((s.1 _).1 m),fun m => False.elim ((s.1 _).2 m),
      fun y ny => t (pair h a i) ⟨y,ny⟩,?_⟩
    intro g
    refine (v a i g).trans ?_
    constructor
    · intro u y ny
      obtain ⟨b,j,r⟩ := decompose h ⟨y,ny⟩
      rw [show y = (pair h b j).val from congrArg Subtype.val r]
      exact u b j
    · exact fun u b j => u _ (pair h b j).property

theorem separate (a : O M) (p' V : M.obj) (v : copy h U a V) (ha : active h a)
    (r : ∀ i b j, Arc M D.edges (pair h a i) (pair h b j) ↔
      b = a ∧ edge M p' i.val j.val) :
    (∀ i, Holds M D.gates (pair h a i) →
      (track h U a i ↔ ∀ b j, Arc M D.edges (pair h a i) (pair h b j) → ¬track h U b j)) ↔
    free M p' V := by
  constructor
  · intro t
    refine ⟨v.1,?_⟩
    intro i g
    refine (v.2 i).trans ((t _ ((s.2.2.1 ..).mpr ⟨ha,g⟩)).trans ?_)
    constructor
    · exact fun f j e y => f a j ((r ..).mpr ⟨rfl,e⟩) ((v.2 _).mp y)
    · intro f b j e y
      obtain ⟨rfl,m⟩ := (r ..).mp e
      exact f _ m ((v.2 _).mpr y)
  · intro f i g
    refine (v.2 i).symm.trans ((f.2 i (((s.2.2.1 ..).mp g).2)).trans ?_)
    constructor
    · intro t b j e y
      obtain ⟨rfl,m⟩ := (r ..).mp e
      exact t _ m ((v.2 _).mpr y)
    · exact fun t j e y => t a j ((r ..).mpr ⟨rfl,e⟩) ((v.2 _).mp y)

theorem bank_iff (t : bank h U X Y Z) :
    sat D U ↔ linked h U ∧ free M p X ∧ free M q Y ∧ free M d Z := by
  have ne := numbers h
  have x := separate h s (zero h) p X t.2.1 (.inl rfl)
    (by intro i b j; rw [s.2.2.2]; grind)
  have y := separate h s (one h) q Y t.2.2.1 (.inr (.inl rfl))
    (by intro i b j; rw [s.2.2.2]; grind)
  have z := separate h s (two h) d Z t.2.2.2 (.inr (.inr rfl))
    (by intro i b j; rw [s.2.2.2]; grind)
  rw [sat_iff h s t.1,← x,← y,← z]
  refine and_congr Iff.rfl ⟨fun u => ⟨u _,u _,u _⟩,?_⟩
  rintro ⟨a,b,c⟩ l i g
  rcases ((s.2.2.1 l i).mp g).1 with rfl|rfl|rfl
  · exact a _ g
  · exact b _ g
  · exact c _ g
end Brief824.Game
