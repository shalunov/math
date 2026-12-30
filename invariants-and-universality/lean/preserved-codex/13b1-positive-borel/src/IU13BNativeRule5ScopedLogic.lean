import IU13BNativeRule5TaggedFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Scope
abbrev codesIn := Compiles

variable {P Q : Local}
theorem ciMem (i j : Nat) : codesIn (fun V _ r => V.mem (r i) (r j)) :=
  ⟨.mem i j,fun _ _ _ _ _ => Iff.rfl⟩
theorem ciEq (i j : Nat) : codesIn (fun _ _ r => r i = r j) :=
  ⟨.eq i j,fun _ _ _ _ _ => Iff.rfl⟩
theorem ciImp (a : codesIn P) (b : codesIn Q) :
    codesIn (fun V H r => P V H r → Q V H r) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨.imp p q,fun V H tr r m => imp_congr (hp V H tr r m) (hq V H tr r m)⟩
theorem ciNot (a : codesIn P) : codesIn (fun V H r => ¬P V H r) :=
  ciImp a (Q := fun _ _ _ => False) ⟨.bot,fun _ _ _ _ _ => Iff.rfl⟩
theorem changeCode (a : codesIn P)
    (e : ∀ V H r, P V H r ↔ Q V H r) : codesIn Q := by
  obtain ⟨p,hp⟩ := a
  exact ⟨p,fun V H tr r m => (hp V H tr r m).trans (e V H r)⟩
theorem ciAnd (a : codesIn P) (b : codesIn Q) :
    codesIn (fun V H r => P V H r ∧ Q V H r) := by
  apply changeCode (ciNot (ciImp a (ciNot b)))
  exact fun _ _ _ => ⟨fun h => ⟨Classical.byContradiction (fun n => h (fun x _ => n x)),
    Classical.byContradiction (fun n => h (fun _ y => n y))⟩,fun h k => k h.1 h.2⟩
theorem ciOr (a : codesIn P) (b : codesIn Q) :
    codesIn (fun V H r => P V H r ∨ Q V H r) := by
  apply changeCode (ciImp (ciNot a) b)
  intro V H r
  exact ⟨fun h => (Classical.em (P V H r)).elim Or.inl (fun n => .inr (h n)),
    fun h n => h.elim (fun p => (n p).elim) id⟩
theorem ciBall (i : Nat) (a : codesIn P) :
    codesIn (fun V H r => ∀ x, V.mem x (r i) → P V H (push x r)) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨.all (.imp (.mem 0 (i+1)) p),?_⟩
  intro V H tr r m
  have read (x : V.obj) (xh : V.mem x H) :=
    hp V H tr (push x r) (by rintro (_|n); exact xh; exact m n)
  exact ⟨fun h x xi => (read _ (tr _ (m i) _ xi)).mp (h x (tr _ (m i) _ xi) xi),
    fun h x xh xi => (read x xh).mpr (h _ xi)⟩
theorem ciBex (i : Nat) (a : codesIn P) :
    codesIn (fun V H r => ∃ x, V.mem x (r i) ∧ P V H (push x r)) := by
  apply changeCode (ciNot (ciBall i (ciNot a)))
  exact fun _ _ _ => ⟨fun h => Classical.byContradiction (fun n =>
    h (fun x m p => n ⟨x,m,p⟩)),fun ⟨x,m,p⟩ h => h x m p⟩
theorem ciPair (z x y : Nat) :
    codesIn (fun V _ r => r z = V.pair (r x) (r y)) := by
  apply changeCode (ciAnd (ciMem x z) (ciAnd (ciMem y z)
    (ciBall z (ciOr (ciEq 0 (x+1)) (ciEq 0 (y+1))))))
  intro V H r
  constructor
  · rintro ⟨a,b,f⟩
    change ∀ u, V.mem u (r z) → u = r x ∨ u = r y at f
    apply V.laws.ext
    intro u
    exact (Iff.intro (f u) (fun h => h.elim (fun e => e.symm ▸ a)
      (fun e => e.symm ▸ b))).trans (V.laws.pair_spec _ _ _).symm
  · intro eq
    exact ⟨eq.symm ▸ (V.laws.pair_spec _ _ _).mpr (.inl rfl),
      eq.symm ▸ (V.laws.pair_spec _ _ _).mpr (.inr rfl),
      fun x hx => (V.laws.pair_spec _ _ _).mp (eq ▸ hx)⟩
theorem ciOrdered (z x y : Nat) :
    codesIn (fun V _ r => r z = V.ordered (r x) (r y)) := by
  apply changeCode (ciBex z (ciBex (z+1) (ciAnd (ciPair 1 (x+2) (x+2))
    (ciAnd (ciPair 0 (x+2) (y+2)) (ciPair (z+2) 1 0)))))
  intro V H r
  change (∃ a, V.mem a (r z) ∧ ∃ b, V.mem b (r z) ∧ a = V.singleton (r x) ∧
    b = V.pair (r x) (r y) ∧ r z = V.pair a b) ↔ _
  exact ⟨by rintro ⟨_,_,_,_,rfl,rfl,h⟩; exact h,fun eq =>
    ⟨_,eq.symm ▸ (V.laws.pair_spec _ _ _).mpr (.inl rfl),
     _,eq.symm ▸ (V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl,rfl,eq⟩⟩

theorem ciChange (p : codesIn P)
    (same : ∀ V : ZFCModel.{0}, ∀ H, V.isTrans H → ∀ r, (∀ n, V.mem (r n) H) → (P V H r ↔ Q V H r)) :
    codesIn Q := by
  obtain ⟨φ,read⟩ := p
  exact ⟨φ,fun V H tr r m => (read V H tr r m).trans (same V H tr r m)⟩

theorem ciIff (p : codesIn P) (q : codesIn Q) :
    codesIn (fun V H r => P V H r ↔ Q V H r) :=
  changeCode (ciAnd (ciImp p q) (ciImp q p))
    (fun _ _ _ => ⟨fun w => ⟨w.1,w.2⟩,fun w => ⟨w.mp,w.mpr⟩⟩)

theorem ciAll (p : codesIn P) :
    codesIn (fun V H r => ∀ x, V.mem x H → P V H (push x r)) := by
  obtain ⟨φ,hφ⟩ := p
  refine ⟨.all φ,?_⟩
  intro V H tr r m
  have upd x (hx : V.mem x H) := hφ V H tr (push x r)
    (by rintro (_|n); exact hx; exact m n)
  exact ⟨fun a x hx => (upd x hx).mp (a x hx),fun a x hx => (upd x hx).mpr (a x hx)⟩

theorem ciSome (p : codesIn P) :
    codesIn (fun V H r => ∃ x, V.mem x H ∧ P V H (push x r)) := by
  apply changeCode (ciNot (ciAll (ciNot p)))
  exact fun _ _ _ => ⟨fun h => Classical.byContradiction (fun n =>
    h (fun x m e => n ⟨x,m,e⟩)),fun ⟨x,m,e⟩ h => h x m e⟩

theorem ciEntry (f i j : Nat) : codesIn (fun V _ r => V.atPair (r f) (r i) (r j)) := by
  apply changeCode (ciBex f (ciOrdered 0 (i+1) (j+1)))
  intro V H r
  change (∃ p, V.mem p (r f) ∧ p = V.ordered (r i) (r j)) ↔ _
  exact ⟨by rintro ⟨_,w,rfl⟩; exact w,fun w => ⟨_,w,rfl⟩⟩

theorem ciSub (a b : Nat) : codesIn (fun V _ r => V.sub (r a) (r b)) :=
  changeCode (ciBall a (ciMem 0 (b+1))) (fun _ _ _ => Iff.rfl)

theorem ciMap (f a b : Nat) :
    codesIn (fun V _ r => V.Map (r f) (r a) (r b)) := by
  have graph := ciBall f (ciBex (a+1) (ciBex (b+2) (ciOrdered 2 1 0)))
  have single := ciBall a (ciBall (b+1) (ciBall (b+2)
    (ciImp (ciEntry (f+3) 2 1) (ciImp (ciEntry (f+3) 2 0) (ciEq 1 0)))))
  apply changeCode (ciAnd graph (ciAnd single (ciBall a (ciBex (b+1) (ciEntry (f+2) 1 0)))))
  intro V H r
  change ((∀ t, V.mem t (r f) → ∃ i, V.mem i (r a) ∧ ∃ j, V.mem j (r b) ∧ t = V.ordered i j) ∧
    (∀ i, V.mem i (r a) → ∀ j, V.mem j (r b) → ∀ k, V.mem k (r b) →
      V.atPair (r f) i j → V.atPair (r f) i k → j = k) ∧
    (∀ i, V.mem i (r a) → ∃ j, V.mem j (r b) ∧ V.atPair (r f) i j)) ↔ _
  constructor
  · rintro ⟨g,w,t⟩
    have eq (i j) (v : V.atPair (r f) i j) : V.app (r f) i = j := by
      apply V.laws.application _ _ _ v
      intro k u
      obtain ⟨i',ia,j',jb,h⟩ := g _ v
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
      obtain ⟨i',_,k',kb,h⟩ := g _ u
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
      exact w _ ia _ kb _ jb u v
    constructor
    · intro x m
      obtain ⟨i,u,j,_,rfl⟩ := g _ m
      exact ⟨_,u,congrArg (V.ordered i) (eq _ _ m).symm⟩
    intro i m
    obtain ⟨j,k,h⟩ := t i m
    rw [eq i j h]
    exact ⟨k,h⟩
  intro m
  refine ⟨?_,fun _ _ _ _ _ _ l t => (map_at m l).symm.trans (map_at m t),
    fun i k => ⟨_,m.2 i k⟩⟩
  intro t k
  obtain ⟨i,p,rfl⟩ := m.1 _ k
  exact ⟨_,p,_,(m.2 i p).1,rfl⟩

end IU13B1.RankClock.Rule5.Scope
