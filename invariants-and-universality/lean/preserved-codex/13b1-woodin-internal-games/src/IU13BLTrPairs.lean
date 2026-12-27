import IU13BLTrBounded

/-! Bounded graph calculus. In particular, an edge quantifier can
range over either endpoint without assuming the domain or range of a
relation is a parameter of the embedding. -/
namespace IU13B1.Large.Lift.Bounded
open IU16410 IU16410.ZFCModel Emb
variable {M : ZFCModel.{0}} {F : (Nat → M.obj) → M.obj → Prop}

theorem pair (M : ZFCModel.{0}) (p a b : Nat) :
    Bounded M (fun s => s p = M.pair (s a) (s b)) := by
  have h : Bounded M (fun s => M.mem (s a) (s p) ∧ M.mem (s b) (s p) ∧
      ∀ z, M.mem z (s p) → z = s a ∨ z = s b) := by
    apply both
    · apply atom
    apply both
    · apply atom
    apply every
    exact (eq M 0 (a+1)).either (eq M 0 (b+1))
  apply h.congr
  intro s
  constructor
  · rintro ⟨l,r,u⟩
    apply M.laws.ext
    intro z
    rw [M.laws.pair_spec]
    exact ⟨u z,fun h => h.elim (fun e => e.symm ▸ l) (fun e => e.symm ▸ r)⟩
  · intro t
    rw [t]
    exact ⟨(M.laws.pair_spec _ _ _).mpr (.inl rfl),(M.laws.pair_spec _ _ _).mpr (.inr rfl),
      fun z => (M.laws.pair_spec _ _ _).mp⟩

theorem ordered (M : ZFCModel.{0}) (p a b : Nat) :
    Bounded M (fun s => s p = M.ordered (s a) (s b)) := by
  have h : Bounded M (fun s => ∃ x, M.mem x (s p) ∧ ∃ y, M.mem y (s p) ∧
      x = M.pair (s a) (s a) ∧ y = M.pair (s a) (s b) ∧ s p = M.pair x y) := by
    apply some
    apply some
    exact (pair M 1 (a+2) (a+2)).both ((pair M 0 (a+2) (b+2)).both (pair M (p+2) 1 0))
  apply h.congr
  intro s
  constructor
  · rintro ⟨x,_,y,_,rfl,rfl,e⟩
    exact e
  · intro t
    rw [t]
    exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),_,
      (M.laws.pair_spec _ _ _).mpr (.inr rfl),rfl,rfl,rfl⟩

theorem edge (M : ZFCModel.{0}) (f a b : Nat) :
    Bounded M (fun s => M.atPair (s f) (s a) (s b)) := by
  have h : Bounded M (fun s => ∃ z, M.mem z (s f) ∧ z = M.ordered (s a) (s b)) := by
    apply some
    exact ordered M 0 (a+1) (b+1)
  exact h.congr fun _ => ⟨fun ⟨_,t,e⟩ => by rw [e] at t; exact t,fun t => ⟨_,t,rfl⟩⟩

theorem diagAll (i : Nat) (h : Bounded M (fun s => F (fun a => s (a+1)) (s 0))) :
    Bounded M (fun s => ∀ p, M.atPair (s i) p p → F s p) :=
  guardedAll (F := fun s p => M.atPair (s i) p p → F s p)
    ((edge M (i+1) 0 0).imp h) (fun _ tx _ m _ no =>
      key_mem tx (m i) (Classical.byContradiction fun n => no fun p => (n p).elim))

theorem keyAll (i j : Nat) (h : Bounded M (fun s => F (fun a => s (a+1)) (s 0))) :
    Bounded M (fun s => ∀ p, M.atPair (s i) p (s j) → F s p) :=
  guardedAll (F := fun s p => M.atPair (s i) p (s j) → F s p)
    ((edge M (i+1) 0 (j+1)).imp h) (fun _ tx _ m _ no =>
      key_mem (u := _) tx (m i) (Classical.byContradiction fun n => no fun p => (n p).elim))

theorem keySome (i j : Nat) (h : Bounded M (fun s => F (fun a => s (a+1)) (s 0))) :
    Bounded M (fun s => ∃ p, M.atPair (s i) p (s j) ∧ F s p) :=
  guarded (F := fun s p => M.atPair (s i) p (s j) ∧ F s p)
    ((edge M (i+1) 0 (j+1)).both h) (fun _ tx _ m _ p => key_mem tx (m i) p.1)

theorem valSome (i j : Nat) (h : Bounded M (fun s => F (fun a => s (a+1)) (s 0))) :
    Bounded M (fun s => ∃ p, M.atPair (s i) (s j) p ∧ F s p) :=
  guarded (F := fun s p => M.atPair (s i) (s j) p ∧ F s p)
    ((edge M (i+1) (j+1) 0).both h) (fun _ tx _ m _ p => edge_mem tx (m i) p.1)

theorem row (M : ZFCModel.{0}) (f p a b : Nat) :
    Bounded M (fun s => M.atPair (s f) (s p) (M.ordered (s a) (s b))) := by
  have h : Bounded M (fun s => ∃ z, M.atPair (s f) (s p) z ∧ z = M.ordered (s a) (s b)) := by
    apply valSome
    exact ordered M 0 (a+1) (b+1)
  exact h.congr fun _ => ⟨fun ⟨_,t,e⟩ => e ▸ t,fun t => ⟨_,t,rfl⟩⟩

end IU13B1.Large.Lift.Bounded
