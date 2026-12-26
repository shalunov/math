import Binary621

open IU16410
namespace IU621
universe u
variable {M : Sets.{u}}
namespace Ctx
variable {C : Ctx M} {a b c : C.env → M.obj}

def Value (C : Ctx M) (a : C.env → M.obj) : Prop :=
  ∀ (D : Ctx M) (r : D.env → C.env), (∀ v, C.Var v → D.Var (fun t => v (r t))) →
    ∀ y, D.Var y → D.Pred (fun t => y t = a (r t))

theorem val (v : C.Var a) : Value C a :=
  fun _ _ u _ hy => eq hy (u _ v)

theorem Value.up (v : Value C a) : Value C.next (fun t => a t.2) :=
  fun D r u => v D (fun t => (r t).2) (fun _ w => u _ (lift w))

theorem Value.atVar (v : Value C a) (w : C.Var b) :
    C.Pred (fun t => b t = a t) := v _ id (fun _ h => h) _ w

theorem Value.bind (v : Value C a) {P : C.env → M.obj → Prop}
    (d : C.next.Pred (fun t => P t.2 t.1)) : C.Pred (fun t => P t (a t)) := by
  apply congr (P := fun t => ∃ x, x = a t ∧ P t x)
  · exact ex (conj (v.up.atVar C.head) d)
  · intro t
    simp

theorem tri {R : M.obj → M.obj → M.obj → Prop} (d : D3 M R)
    (v : Value C a) (w : Value C b) (u : Value C c) :
    C.Pred (fun t => R (a t) (b t) (c t)) := by
  apply v.bind (P := fun t x => R x (b t) (c t))
  apply w.up.bind (P := fun t y => R t.1 y (c t.2))
  apply u.up.up.bind (P := fun t z => R t.2.1 t.1 z)
  exact d _ _ _ _ (lift (lift C.head)) (lift C.next.head) C.next.next.head

theorem two {R : M.obj → M.obj → Prop} (d : D2 M R)
    (v : Value C a) (w : Value C b) : C.Pred (fun t => R (a t) (b t)) := by
  apply v.bind (P := fun t x => R x (b t))
  apply w.up.bind (P := fun t y => R t.1 y)
  exact d _ _ _ (lift C.head) C.next.head

theorem Value.suc (v : Value C a) (h : ZF M) : Value C (fun t => M.succ (a t)) := by
  intro D r u z hz
  have g : Value D (fun t => a (r t)) := fun E p w =>
    v E (fun t => r (p t)) (fun _ e => w _ (u _ e))
  exact two (R := fun x y => y = M.succ x) h.succDef g (val hz)

theorem Value.get [iu : IU611.ZF M] (v : Value C a) (w : Value C b) :
    Value C (fun t => IU611.get M (a t) (b t)) := by
  intro D r u z hz
  have g : Value D (fun t => a (r t)) := fun E p w =>
    v E (fun t => r (p t)) (fun _ e => w _ (u _ e))
  have k : Value D (fun t => b (r t)) := fun E p t =>
    w E (fun e => r (p e)) (fun _ e => t _ (u _ e))
  refine tri (R := fun f x y => y = IU611.get M f x) ?_ g k (val hz)
  intro E f x y hf hx hy
  refine ⟨IU611.F.getAt 0 1 2,push y (push f (fun _ => x)),?_,?_⟩
  · rintro (_|_|_) <;> assumption
  · exact fun _ => IU611.F.getH

theorem Value.memV (v : Value C a) (w : Value C b) : C.Pred (fun t => M.mem (a t) (b t)) :=
  two (R := M.mem) (fun _ _ _ => mem) v w

theorem Value.eqV (v : Value C a) (w : Value C b) : C.Pred (fun t => a t = b t) :=
  two (R := Eq) (fun _ _ _ => eq) v w

theorem cn (C : Ctx M) (a : M.obj) : C.Value (fun _ => a) := val (C.const a)
theorem hd (C : Ctx M) : C.next.Value Prod.fst := val C.head

end Ctx
end IU621
