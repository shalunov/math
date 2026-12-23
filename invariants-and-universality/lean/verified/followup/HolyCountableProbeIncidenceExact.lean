module
public import HolyUncountableWitnessExact

@[expose] public section
open scoped Cardinal Classical
open Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev HolyCountVertex (I : Type u) := HolyOmega.{u} ⊕ₗ (I ×ₗ (HolyOmega.{u} ⊕ₗ HolyOmega.{u}))
abbrev HolyEarlier (I : Type u) [LT I] := {t : I × I // t.1 < t.2}

def holyCountQ {I : Type u} (x : HolyOmega.{u}) : HolyCountVertex I := holyLeft x

def holyCountA {I : Type u} (i : I) (x : HolyOmega.{u}) : HolyCountVertex I :=
  holyRight (toLex (i,holyLeft x))

def holyCountP {I : Type u} (i : I) (x : HolyOmega.{u}) : HolyCountVertex I :=
  holyRight (toLex (i,holyRight x))

theorem holyCountQ_inj {I : Type u} {a b : HolyOmega.{u}} (h : holyCountQ (I:=I) a = holyCountQ b) :
    a = b := holyLeft_injective h

theorem holyCountA_inj {I : Type u} {i j : I} {a b : HolyOmega.{u}}
    (h : holyCountA i a = holyCountA j b) : i = j ∧ a = b := by
  have h' := holyRight_injective h
  exact ⟨congrArg Prod.fst h',holyLeft_injective (congrArg Prod.snd h')⟩

theorem holyCountP_inj {I : Type u} {i j : I} {a b : HolyOmega.{u}}
    (h : holyCountP i a = holyCountP j b) : i = j ∧ a = b := by
  have h' := holyRight_injective h
  exact ⟨congrArg Prod.fst h',holyRight_injective (congrArg Prod.snd h')⟩

def holyCountRole {I : Type u} (x : HolyCountVertex I) : ℕ :=
  match ofLex x with
  | .inl _ => 0
  | .inr y => match ofLex (ofLex y).2 with
    | .inl _ => 1
    | .inr _ => 2

def holyCountArc {I : Type u} [LT I] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (x y : HolyCountVertex I) : Prop :=
  ∃ t : HolyEarlier I,
    (x = holyCountQ (e t.val) ∧ y = holyCountP t.val.1 (e t.val)) ∨
    (x = holyCountP t.val.1 (e t.val) ∧ ∃ n, y = holyCountA t.val.1 n) ∨
    (x = holyCountQ (e t.val) ∧ ∃ n, y = holyCountA t.val.2 (s (t.val.1,n)))

def holyCountGraph {I : Type u} [LT I] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) : SimpleGraph (HolyCountVertex I) where
  Adj x y := holyCountArc e s x y ∨ holyCountArc e s y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x h
    rcases h with (⟨t,h⟩|⟨t,h⟩) <;>
      rcases h with (⟨h₁,h₂⟩|⟨h₁,n,h₂⟩|⟨h₁,n,h₂⟩) <;>
      have h' := h₁.symm.trans h₂ <;> cases h'⟩

theorem holyCount_p_neighbors {I : Type u} [LT I] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (t : HolyEarlier I) :
    (holyCountGraph e s).neighborSet (holyCountP t.val.1 (e t.val)) =
      insert (holyCountQ (e t.val)) (Set.range (holyCountA t.val.1)) := by
  ext x
  change (holyCountArc e s (holyCountP t.val.1 (e t.val)) x ∨
      holyCountArc e s x (holyCountP t.val.1 (e t.val))) ↔ _
  constructor
  · rintro (⟨t',h⟩|⟨t',h⟩)
    · rcases h with (⟨h₁,_⟩|⟨h₁,n,rfl⟩|⟨h₁,_,_⟩)
      · cases h₁
      · have ht : t = t' := Subtype.ext (e.injective (holyCountP_inj h₁).2)
        subst t'
        exact Set.mem_insert_of_mem _ ⟨n,rfl⟩
      · cases h₁
    · rcases h with (⟨rfl,h₂⟩|⟨_,n,h₂⟩|⟨_,n,h₂⟩)
      · have ht : t = t' := Subtype.ext (e.injective (holyCountP_inj h₂).2)
        subst t'
        exact Set.mem_insert _ _
      · exact False.elim (by have hh : (2 : ℕ) = 1 := congrArg holyCountRole h₂; cases hh)
      · exact False.elim (by have hh : (2 : ℕ) = 1 := congrArg holyCountRole h₂; cases hh)
  · intro h
    rcases Set.mem_insert_iff.mp h with rfl | ⟨n,rfl⟩
    · exact Or.inr ⟨t,Or.inl ⟨rfl,rfl⟩⟩
    · exact Or.inl ⟨t,Or.inr (Or.inl ⟨rfl,n,rfl⟩)⟩

theorem holyCount_q_neighbors {I : Type u} [LT I] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (t : HolyEarlier I) :
    (holyCountGraph e s).neighborSet (holyCountQ (e t.val)) =
      insert (holyCountP t.val.1 (e t.val)) (Set.range (fun n => holyCountA t.val.2 (s (t.val.1,n)))) := by
  ext x
  change (holyCountArc e s (holyCountQ (e t.val)) x ∨
      holyCountArc e s x (holyCountQ (e t.val))) ↔ _
  constructor
  · rintro (⟨t',h⟩|⟨t',h⟩)
    · rcases h with (⟨h₁,rfl⟩|⟨h₁,_,_⟩|⟨h₁,n,rfl⟩)
      · have ht : t = t' := Subtype.ext (e.injective (holyCountQ_inj h₁))
        subst t'
        exact Set.mem_insert _ _
      · cases h₁
      · have ht : t = t' := Subtype.ext (e.injective (holyCountQ_inj h₁))
        subst t'
        exact Set.mem_insert_of_mem _ ⟨n,rfl⟩
    · rcases h with (⟨_,h₂⟩|⟨_,n,h₂⟩|⟨_,n,h₂⟩)
      · cases h₂
      · cases h₂
      · cases h₂
  · intro h
    rcases Set.mem_insert_iff.mp h with rfl | ⟨n,rfl⟩
    · exact Or.inl ⟨t,Or.inl ⟨rfl,rfl⟩⟩
    · exact Or.inl ⟨t,Or.inr (Or.inr ⟨rfl,n,rfl⟩)⟩

theorem holyCount_principal_neighbors {I : Type u} [LT I] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (i : I) (n : HolyOmega.{u}) :
    ∃ q : HolyOmega.{u},
      (holyCountGraph e s).neighborSet (holyCountA i n) ⊆ insert (holyCountQ q) (Set.range (holyCountP i)) := by
  let C := {t : HolyEarlier I | t.val.2 = i ∧ ∃ m, s (t.val.1,m) = n}
  have huniq : ∀ a b : C, a = b := by
    rintro ⟨a,ha,⟨m,hm⟩⟩ ⟨b,hb,⟨n',hn'⟩⟩
    have h₁ := congrArg Prod.fst (s.injective (hm.trans hn'.symm))
    exact Subtype.ext (Subtype.ext (Prod.ext h₁ (ha.trans hb.symm)))
  let q := if h : C.Nonempty then e h.choose.val else Ordinal.ToType.mk ⟨0,Ordinal.omega0_pos⟩
  refine ⟨q,?_⟩
  intro x
  change (holyCountArc e s (holyCountA i n) x ∨ holyCountArc e s x (holyCountA i n)) → _
  rintro (⟨t,h⟩|⟨t,h⟩)
  · rcases h with (⟨h₁,_⟩|⟨h₁,_,_⟩|⟨h₁,_,_⟩) <;> cases h₁
  · rcases h with (⟨_,h₂⟩|⟨rfl,m,h₂⟩|⟨rfl,m,h₂⟩)
    · cases h₂
    · have hi := (holyCountA_inj h₂).1
      exact Set.mem_insert_of_mem _ ⟨e t.val,congrArg (fun i => holyCountP i (e t.val)) hi⟩
    · have ht : t ∈ C := ⟨(holyCountA_inj h₂).1.symm,m,(holyCountA_inj h₂).2.symm⟩
      have h : C.Nonempty := ⟨t,ht⟩
      have he := congrArg (fun a : C => e a.val.val) (huniq ⟨t,ht⟩ ⟨h.choose,h.choose_spec⟩)
      have hq : q = e h.choose.val := by
        dsimp only [q]
        rw [dite_eq_left h]
      exact Set.mem_insert_iff.mpr (Or.inl (congrArg holyCountQ (he.trans hq.symm)))

#print axioms holyCount_p_neighbors
#print axioms holyCount_principal_neighbors
end
end IU.Root.Ch17.JointGroups
