module
public import UniformArrayCoreExact
public import Mathlib.Algebra.Lie.Basic

/-! Theorem 15.6.1 (printed p. 297). Count presentations on subsets of Λ.
The two tables are addition and bracket for Lie rings. For the multiplicative
reducts there is just one table, repeated in the second slot. -/

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
open IU.Root.Packing
noncomputable section
namespace Presentations

variable {c : Cardinal.{u}}

/-- A carrier and the graphs of two operations, all on subsets of the same Λ. -/
abbrev Code (c : Cardinal.{u}) :=
  Set (Slot c) × Set (Slot c × Slot c × Slot c) × Set (Slot c × Slot c × Slot c)

theorem card (hc : ℵ₀ ≤ c) : Cardinal.mk (Code c) ≤ 2 ^ c := by
  have hs : Cardinal.mk (Slot c) ≤ c := (Cardinal.mk_ord_toType _).le
  have h2 : ℵ₀ ≤ 2 ^ c := hc.trans (Cardinal.cantor c).le
  have hp {X : Type u} (h : Cardinal.mk X ≤ c) : Cardinal.mk (Set X) ≤ 2 ^ c :=
    Cardinal.mk_set.trans_le (Cardinal.power_le_power_left two_ne_zero h)
  have h3 := hp (slot_card_pair hc hs (slot_card_pair hc hs hs))
  exact slot_card_pair h2 (hp hs) (slot_card_pair h2 h3 h3)

def graph {S : Type u} (t : S ↪ Slot c) (f : S → S → S) : Set (Slot c × Slot c × Slot c) :=
  Set.range (fun p : S × S => (t p.1,t p.2,t (f p.1 p.2)))

/-- On equal presentations the correspondence of labels respects each
operation, even on a carrier that might be empty. -/
theorem graph_map {S T : Type u} {s : S ↪ Slot c} {t : T ↪ Slot c}
    {f : S → S → S} {g : T → T → T} (e : S ↪ T) (he : ∀ x, t (e x) = s x)
    (hg : graph s f = graph t g) (x y : S) : e (f x y) = g (e x) (e y) := by
  have h : (s x,s y,s (f x y)) ∈ graph t g := hg ▸ (show _ ∈ graph s f from ⟨(x,y),rfl⟩)
  obtain ⟨⟨a,b⟩,hab⟩ := h
  change (t a,t b,t (g a b)) = (s x,s y,s (f x y)) at hab
  obtain ⟨ha,hb,hg'⟩ := (show t a = s x ∧ t b = s y ∧ t (g a b) = s (f x y) by
    simpa only [Prod.mk.injEq] using hab)
  have ea : a = e x := t.injective (ha.trans (he x).symm)
  have eb : b = e y := t.injective (hb.trans (he y).symm)
  rw [← ea,← eb]
  exact t.injective ((he _).trans hg'.symm)

structure Model (K : Type u → Type u) (c : Cardinal.{u}) where
  carrier : Type u
  str : K carrier
  tag : carrier ↪ Slot c

variable {K : Type u → Type u}
variable (f g : ∀ S : Type u, K S → S → S → S)

def code (M : Model K c) : Code c :=
  (Set.range M.tag, graph M.tag (f _ M.str), graph M.tag (g _ M.str))

/-- Only realized presentations index the family. Keep one actual model of
each. Its size is witnessed by the same injection into Λ. -/
theorem family (hc : ℵ₀ ≤ c) :
    ∃ (I : Type u) (H : I → Type u) (a : ∀ i, K (H i)),
      Cardinal.mk I ≤ 2 ^ c ∧ (∀ i, Cardinal.mk (H i) ≤ c) ∧
      ∀ (S : Type u) (b : K S), Cardinal.mk S ≤ c →
        ∃ i, ∃ e : S ↪ H i, (∀ x y, e (f S b x y) = f _ (a i) (e x) (e y)) ∧
          ∀ x y, e (g S b x y) = g _ (a i) (e x) (e y) := by
  let I := Set.range (code (c := c) f g)
  let M : I → Model K c := fun i => i.property.choose
  refine ⟨I,fun i => (M i).carrier,fun i => (M i).str,
    (Cardinal.mk_set_le I).trans (card hc),
    fun i => (Cardinal.mk_le_of_injective (M i).tag.injective).trans_eq
      (Cardinal.mk_ord_toType _), ?_⟩
  intro S b hS
  let s := toOrdinalSlots hS
  let N : Model K c := ⟨S,b,s⟩
  let i : I := ⟨code f g N,N,rfl⟩
  let t := (M i).tag
  have h : code f g N = code f g (M i) := i.property.choose_spec.symm
  have hr : Set.range s = Set.range t := congrArg Prod.fst h
  have hex (x : S) : ∃ y, t y = s x := by
    change s x ∈ Set.range t
    exact hr ▸ (show s x ∈ Set.range s from ⟨x,rfl⟩)
  choose m hm using hex
  let e : S ↪ (M i).carrier := ⟨m, fun x y hxy =>
    s.injective ((hm x).symm.trans ((congrArg t hxy).trans (hm y)))⟩
  exact ⟨i,e,graph_map (s := s) (t := t) e hm (congrArg (fun r => r.2.1) h),
    graph_map (s := s) (t := t) e hm (congrArg (fun r => r.2.2) h)⟩

end Presentations

/-- Every multiplicative guest can use this same family after forgetting
zero, addition and scalar multiplication where present. -/
theorem semigroup_count {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) :
    ∃ (I : Type u) (H : I → Type u) (inst : ∀ i, Semigroup (H i)), letI := inst
      Cardinal.mk I ≤ 2 ^ c ∧ (∀ i, Cardinal.mk (H i) ≤ c) ∧
      ∀ (S : Type u) [Semigroup S], Cardinal.mk S ≤ c →
        ∃ i, ∃ e : S ↪ H i, ∀ x y, e (x * y) = e x * e y := by
  let op (S : Type u) (s : Semigroup S) : S → S → S := letI := s; (· * ·)
  obtain ⟨I,H,inst,hI,hH,h⟩ := Presentations.family op op hc
  refine ⟨I,H,inst,hI,hH,?_⟩
  intro S s hS
  obtain ⟨i,e,he,_⟩ := h S s hS
  exact ⟨i,e,he⟩

/-- A multiplication-preserving map of groups preserves the full group
structure. The hosts here are arbitrary groups. -/
theorem group_count {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) :
    ∃ (I : Type u) (H : I → Type u) (inst : ∀ i, Group (H i)), letI := inst
      Cardinal.mk I ≤ 2 ^ c ∧ (∀ i, Cardinal.mk (H i) ≤ c) ∧
      ∀ (S : Type u) [Group S], Cardinal.mk S ≤ c →
        ∃ i, ∃ e : S →* H i, Function.Injective e := by
  let op (S : Type u) (s : Group S) : S → S → S := letI := s; (· * ·)
  obtain ⟨I,H,inst,hI,hH,h⟩ := Presentations.family op op hc
  refine ⟨I,H,inst,hI,hH,?_⟩
  intro S s hS
  obtain ⟨i,e,he,_⟩ := h S s hS
  exact ⟨i,MonoidHom.mk' e he,e.injective⟩

/-- The Lie ring tables use no ground-field data. -/
theorem lie_ring_count {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) :
    ∃ (I : Type u) (H : I → Type u) (inst : ∀ i, LieRing (H i)), letI := inst
      Cardinal.mk I ≤ 2 ^ c ∧ (∀ i, Cardinal.mk (H i) ≤ c) ∧
      ∀ (S : Type u) [LieRing S], Cardinal.mk S ≤ c →
        ∃ i, ∃ e : S →+ H i, Function.Injective e ∧ ∀ x y, e ⁅x,y⁆ = ⁅e x,e y⁆ := by
  let add (S : Type u) (s : LieRing S) : S → S → S := letI := s; (· + ·)
  let br (S : Type u) (s : LieRing S) : S → S → S := letI := s; fun x y => ⁅x,y⁆
  obtain ⟨I,H,inst,hI,hH,h⟩ := Presentations.family add br hc
  refine ⟨I,H,inst,hI,hH,?_⟩
  intro S s hS
  obtain ⟨i,e,ha,hb⟩ := h S s hS
  exact ⟨i,AddMonoidHom.mk' e ha,e.injective,hb⟩

#print axioms semigroup_count
#print axioms group_count
#print axioms lie_ring_count
end
end IU.Root.Ch17.JointGroups.Boundary
