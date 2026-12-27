import IU13BWCoherence
import IU13B1Press

/-! Separate arbitrary predicates from the ordinal club by double singletons. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
universe u
variable {M : ZFCModel.{u}} {δ θ H V A B C X N j κ l β x y z : M.obj}

def tag (M : ZFCModel.{u}) (x : M.obj) := M.singleton (M.singleton x)

theorem one_value (M : ZFCModel.{u}) (x y : M.obj) :
    M.mem y (M.singleton x) ↔ y = x := by
  rw [Sets.singleton,M.laws.pair_spec,or_self]

theorem tag_inj (e : tag M x = tag M y) : x = y := by
  have s : M.mem (M.singleton x) (tag M y) := e ▸ (one_value M _ _).mpr rfl
  have p := (one_value M _ _).mp s
  exact (one_value M _ _).mp (p ▸ (one_value M x x).mpr rfl)

theorem tag_not_trans (M : ZFCModel.{u}) (x : M.obj) : ¬M.isTrans (tag M x) := by
  intro h
  have e : x = M.singleton x := (one_value M _ _).mp
    (h _ ((one_value M _ _).mpr rfl) _ ((one_value M _ _).mpr rfl))
  have a := (one_value M x x).mpr rfl
  rw [← e] at a
  exact not_self M _ a

theorem levels.singleton (v : levels M θ H) (t : M.mem l (M.succ θ))
    (lt : M.mem β l) (m : M.mem x (M.app H β)) :
    M.mem (M.singleton x) (M.app H l) := by
  apply (v.2 _ t _).mpr
  exact ⟨β,lt,fun y p => ((one_value M x y).mp p).symm ▸ m⟩

theorem levels.tag_mem (v : levels M δ H) (i : M.InfiniteCard δ)
    (m : M.mem x (M.app H δ)) : M.mem (tag M x) (M.app H δ) := by
  obtain ⟨a,ha,q⟩ := (v.2 _ (at_top _ _) _).mp m
  obtain ⟨b,hb,ab⟩ := larger i ha
  obtain ⟨c,hc,bc⟩ := larger i hb
  exact v.singleton (at_top _ _) hc (v.singleton (below_top hc) bc
    ((v.2 _ (below_top hb) x).mpr ⟨_,ab,q⟩))

def Marked (M : ZFCModel.{u}) (δ A B C β : M.obj) :=
  (∀ x, M.mem x δ → (M.mem x B ↔ M.mem x C ∧ M.mem β x)) ∧
  ∀ x, M.mem (tag M x) B ↔ M.mem x A

theorem mark (v : levels M δ H) (i : M.InfiniteCard δ)
    (s : M.sub A (M.app H δ)) (d : M.sub C δ) (β : M.obj) :
    ∃ B, M.sub B (M.app H δ) ∧ Marked M δ A B C β := by
  obtain ⟨B,t⟩ := M.cut (M.app H δ) (push C (push β (M.env A)))
    (fun w => (M.mem (w 0) (w 1) ∧ M.mem (w 2) (w 0)) ∨
      ∃ x y, M.mem x (w 3) ∧ y = M.pair x x ∧ w 0 = M.pair y y) (by int16410)
  change ∀ z, M.mem z B ↔ M.mem z (M.app H δ) ∧
    ((M.mem z C ∧ M.mem β z) ∨ ∃ x y, M.mem x A ∧ y = M.singleton x ∧ z = M.singleton y) at t
  refine ⟨B,fun z h => ((t _).mp h).1,?_,?_⟩
  · intro x hx
    constructor
    · intro h
      rcases ((t _).mp h).2 with p|⟨u,_,_,rfl,rfl⟩
      · exact p
      · exact (tag_not_trans M u (i.1.1.2.1 _ hx)).elim
    · exact fun p => (t _).mpr ⟨v.ordinals i.1.1 (at_top _ _) _ hx,.inl p⟩
  · intro x
    constructor
    · intro h
      rcases ((t _).mp h).2 with p|⟨u,_,m,rfl,e⟩
      · exact (tag_not_trans M x (i.1.1.2.1 _ (d _ p.1))).elim
      · exact (tag_inj (y := u) e).symm ▸ m
    · exact fun p => (t _).mpr ⟨v.tag_mem i (s _ p),.inr ⟨x,_,p,rfl,rfl⟩⟩

end IU13B1.Large
