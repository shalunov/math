import D8111Queue

/-! Analytic boundedness for these fibers via a common countable
well-founded system of finite simultaneous splitting tests. An internal
infinite run would give one play and an internally enumerable family
of its feasible nodes splitting above every member, contrary to Thin. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {r : Real M} {g : Fn M}
theorem no_run (t : Thin r) (h : Inside g) (d : ∀ i, Next r (g i) (g (S i))) : False := by
  let L := fun i => trail (g i)
  have a : Inside L := graph_exists (((FnV.fixed h).call (Num.norm (V.root _))).hi.lo)
  obtain ⟨f,u,b,_⟩ := growing_limit a (fun i => (d i).2.1)
  let nodes := fun i => slot (g i) 0
  have fn : Inside nodes :=
    graph_exists (slotD ((FnV.fixed h).call (Num.norm (V.root _))) (Num.const 0))
  have hold (m : N M) : ∀ i, m ≤ countQ (g i) →
      slot (g i) m = nodes (plus i m) := by
    apply D.ind (r:=fun m => ∀ i, m ≤ countQ (g i) → slot (g i) m = nodes (plus i m)) _ _ _ m
    · apply D.allN
      let n := (Num.norm (V.root M)).up
      let j := Num.norm (V.last (base M))
      let f := FnV.fixed h (A:=(base M).up)
      exact (n.le (f.call j).lo).imp ((slotD (f.call j) n).eq
        ((FnV.fixed fn).call (j.add n)))
    · intro i _; rw [p0]
    intro j ih i e
    have z := Sle.mp e
    have k := ih (S i) (by rw [(d i).1]; exact ll (le_of_lt z) (le_of_lt (next _)))
    rw [sp] at k
    rw [ps,← k,(d i).2.2.1 _ z]
  apply disjoint_jump (g:=nodes) (p:=unmix u) t (fun i => fits_pass (d i).2.2.2.2 u (b _)) fn
  intro i
  let n := countQ (g i)
  have y : n ≤ countQ (g (S i)) := by rw [(d i).1]; exact le_of_lt (next _)
  have z : S n ≤ countQ (g (S i)) := by rw [(d i).1]; exact refl _
  refine ⟨plus (S i) n,plus (S i) (S n),?_⟩
  rw [← hold n _ y,← hold (S n) _ z]
  exact (d i).2.2.2.1

def InductiveOrder (R : N M → N M → Prop) :=
  ∀ X : M.obj, (∀ a, (∀ b, R a b → readN X b) → readN X a) → ∀ a, readN X a

theorem from_no_run {R : N M → N M → Prop}
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}, Num A i → Num A j →
      D A (fun z => R (i z) (j z)))
    (h : ∀ g : Fn M, Inside g → (∀ i, R (g i) (g (S i))) → False) :
    InductiveOrder R := by
  intro X step a
  apply not_not.mp
  intro bad
  let P := fun i j => R i j ∧ ¬ readN X j
  let T := fun (_ : N M) i => minim (P i)
  have td : Step T := by
    intro Γ A i j _ m
    apply minD
    let n := Num.norm (V.last A)
    exact (d m.up n).and (n.v.mem (V.const X)).neg
  have ev (i) (u : ¬readN X i) : P i (T 0 i) := by
    have e : ∃ j, P i j := by
      apply not_not.mp
      intro w
      exact u (step _ fun j p => not_not.mp fun f => w ⟨j,p,f⟩)
    exact (min_spec (P:=P i) (fun n => (d (Num.const _) n).and (n.v.mem (V.const X)).neg) e).1
  let g := iter a T
  have b : Inside g := iter_in td
  have u : ∀ i, ¬readN X (g i) := by
    apply D.ind (r:=fun i => ¬readN X (g i))
    · exact (((FnV.fixed b).call (Num.norm (V.root M))).v.mem (V.const X)).neg
    · unfold g; rwa [iter_zero a td]
    intro i e
    unfold g; rw [iter_succ a td]
    exact (ev _ e).2
  apply h g b
  intro i
  unfold g; rw [iter_succ a td]
  exact (ev _ (u i)).1

theorem InductiveOrder.induct {R : N M → N M → Prop} (h : InductiveOrder R)
    {P : N M → Prop} (p : Internal P)
    (step : ∀ a, (∀ b, R a b → P b) → P a) (a : N M) : P a := by
  obtain ⟨X,e⟩ := internal_set p
  exact (e a).mp (h X (fun v s => (e v).mpr (step v (fun i u => (e _).mp (s i u)))) a)

theorem uniform_bound (t : Thin r) : InductiveOrder (Next r) :=
  from_no_run (fun i j => nextD (RV.const r) i j) (fun _ u => no_run t u)

theorem order_code (r : Real M) : ∃ W : Real M, ∀ a b, Mark W a b ↔ Next r a b :=
  let n := Num.norm (V.root M)
  mark_set (Next r) (nextD (RV.const r) n.lo n.hi)

end IU8111DC
