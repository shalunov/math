import IU1643Hechler

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL
/-- A membership structure in the definitional expansion of the calculus.
The ZFC axioms constrain all five operations, including the default on
a nonfunctional graph. The carrier and membership are literal sets. -/
structure Operations where
  nil : V
  ins : V → V → V
  union : V → V
  power : V → V
  app : V → V → V

def value (o : Operations) (l : List V) : T → V
  | .v i => l.getD i o.nil
  | .nil => o.nil
  | .ins a b => o.ins (value o l a) (value o l b)
  | .union a => o.union (value o l a)
  | .pow a => o.power (value o l a)
  | .app a b => o.app (value o l a) (value o l b)

def satisfies (W : V) (o : Operations) (l : List V) : F → Prop
  | .bot => False
  | .mem x y => value o l x ∈ value o l y
  | .eq x y => value o l x = value o l y
  | .imp p q => satisfies W o l p → satisfies W o l q
  | .all p => ∀ x ∈ W, satisfies W o (x::l) p

def Model (W : V) (A : F → Prop) :=
  ∃ o : Operations, (∀ l : List V, (∀ x ∈ l, x ∈ W) → ∀ t, value o l t ∈ W) ∧
    ∀ p, A p → ∀ l, (∀ x ∈ l, x ∈ W) → satisfies W o l p

variable {D : Book} {M : Set V} {G : Set P}

def pre (M : Set V) (x : V) :=
  if h : ∃ z ∈ M, πM M z = x then h.choose else ∅

def operations (M : Set V) : Operations :=
  ⟨πM M ∅,fun x y => πM M (insert (pre M x) (pre M y)),
    fun x => πM M (ZFSet.sUnion (pre M x)),fun x => πM M (ZFSet.powerset (pre M x)),
    fun x y => πM M (valAt (pre M x) (pre M y))⟩

variable (g : Ground D M G)
include g

theorem pre_π {x : V} (h : x ∈ M) : pre M (πM M x) = x := by
  have a : ∃ z ∈ M, πM M z = πM M x := ⟨x,h,rfl⟩
  rw [pre,dite_eq_left a]
  exact π_inj g a.choose_spec.1 h a.choose_spec.2

theorem value_π (l : List V) (hl : elem M l) (t : T) :
    value (operations M) (l.map (πM M)) t = πM M (ev (envOf l) t) := by
  induction t with
  | v n =>
    induction l generalizing n with
    | nil => cases n <;> rfl
    | cons x l ih =>
      cases n with
      | zero => rfl
      | succ n => exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) n
  | nil => rfl
  | ins a b ha hb | app a b ha hb =>
    rw [value,ha,hb]
    simp only [operations,pre_π g (g.elementary.terms l hl a),pre_π g (g.elementary.terms l hl b)]
    rfl
  | union a ha | pow a ha =>
    rw [value,ha]
    simp only [operations,pre_π g (g.elementary.terms l hl a)]
    rfl

theorem truth_π (l : List V) (hl : elem M l) (p : F) :
    satisfies (world g) (operations M) (l.map (πM M)) p ↔ inside M l p := by
  induction p generalizing l with
  | bot => exact Iff.rfl
  | mem a b =>
    rw [satisfies,value_π g l hl,value_π g l hl]
    exact π_mem g (g.elementary.terms l hl a) _
  | eq a b =>
    rw [satisfies,value_π g l hl,value_π g l hl]
    exact ⟨π_inj g (g.elementary.terms l hl a) (g.elementary.terms l hl b),congrArg _⟩
  | imp p q hp hq => exact imp_congr (hp _ hl) (hq _ hl)
  | all p ih =>
    have sub {x : V} (h : x ∈ M) : elem M (x::l) := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact h
      · exact hl y hy
    constructor
    · exact fun h x hx => (ih _ (sub hx)).mp (h _ (π_world g hx))
    · intro h y hy
      obtain ⟨x,hx,rfl⟩ := (mem_world g _).mp hy
      exact (ih _ (sub hx)).mpr (h x hx)

theorem world_model : Model (world g) GroundTheory := by
  have liftList (l : List V) (hl : ∀ x ∈ l, x ∈ world g) :
      ∃ a, elem M a ∧ a.map (πM M) = l := by
    induction l with
    | nil => exact ⟨[],by simp [elem]⟩
    | cons x l ih =>
      obtain ⟨y,hy,rfl⟩ := (mem_world g _).mp (hl x List.mem_cons_self)
      obtain ⟨a,ha,rfl⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
      refine ⟨y::a,?_,rfl⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hy
      · exact ha u hu
  refine ⟨operations M,?_,?_⟩
  · intro l hl t
    obtain ⟨a,ha,rfl⟩ := liftList l hl
    rw [value_π g a ha]
    exact π_world g (g.elementary.terms a ha t)
  · intro p hp l hl
    obtain ⟨a,ha,rfl⟩ := liftList l hl
    exact (truth_π g a ha p).mpr (g.axioms p hp a ha)

theorem world_countable : Countable ↥(world g) := by
  have : Countable M := g.small.to_subtype
  have h : (world g : Set V) ⊆ Set.range (fun z : M => πM M z.val) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (mem_world g _).mp hz
    exact ⟨⟨x,hx⟩,rfl⟩
  exact ((Set.countable_range _).mono h).to_subtype

theorem extension_countable : Countable ↥(extensionM g) := by
  have := world_countable g
  let range := fun z : ↥(world g) => IUActualGroundForcing.val (internal g) (filterM g) z.val
  have h : (extensionM g : Set V) ⊆ Set.range range := by
    intro z hz
    obtain ⟨t,ht,_,rfl⟩ := (IUActualGroundForcing.mem_extension _ _ _).mp hz
    exact ⟨⟨t,ht⟩,rfl⟩
  exact ((Set.countable_range _).mono h).to_subtype

end
end InvariantsUniversality.FixedMoving.Iteration
