import Pad1645
import Readback1645
import Mathlib.Algebra.Group.Defs

/-! A checked abelian group on the full ordinal, and evaluation on
arbitrary finite tuples of names. All comparisons are local. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.TG
open Cardinal IU1631 IU1632
universe u
variable {B X I : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}}
variable (e : X ≃ Color a)

def point (u : X) : Val B a := pureColor B (e u)

def At (p : B) (x : Val B a) (u : X) : Prop := p ≤ x.agree (point e u)

variable {e} {p q : B} {x y : Val B a} {u v : X}

theorem At.mono (h : At e p x u) (hp : q ≤ p) : At e q x u := hp.trans h

theorem At.move (h : At e p x u) (he : p ≤ y.agree x) : At e p y u :=
  Test.trans he h

theorem At.eq (hx : At e p x u) (hy : At e p y u) : p ≤ x.agree y :=
  Test.trans hx (hy.trans_eq (Index.agree_symm _ _))

theorem pointAt (p : B) (u : X) : At e p (point e u) u := le_top.trans (Index.agree_self _).ge

theorem piece_point (z : Val B a) (u : X) :
    z.agree (point e u) = z.piece (e u) := by
  have h : point e u = Test.atom (e u) :=
    (agree_eq_top_iff _ _).mp ((Test.atom_at _ _).trans (pureColor_at B (e u)))
  rw [h, Test.atom_at]

theorem separated (hne : u ≠ v) :
    (point (B := B) e u).agree (point e v) = ⊥ := by
  rw [piece_point]
  have h := ((point (B := B) e u).apart (e.injective.ne hne)).le_bot
  unfold point at *
  rwa [pureColor_at, top_inf_eq, le_bot_iff] at h

variable (e)
theorem casesName (p : B) (x : Val B a) {b : B}
    (h : ∀ q ≤ p, ∀ u, At e q x u → q ≤ b) : p ≤ b := by
  calc
    p = ⨆ i, p ⊓ x.piece i := by rw [← inf_iSup_eq, x.total, inf_top_eq]
    _ ≤ b := iSup_le fun i => h _ inf_le_left (e.symm i) (by
      unfold At
      rw [piece_point, e.apply_symm_apply]
      exact inf_le_right)

theorem casesTuple [Finite I] [Nonempty X] (p : B) (x : I → Val B a) {b : B}
    (h : ∀ q ≤ p, ∀ u : I → X, (∀ i, At e q (x i) (u i)) → q ≤ b) : p ≤ b := by
  classical
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∀ q ≤ p, ∀ u : I → X,
      (∀ i, i ∉ s → At e q (x i) (u i)) → q ≤ b by
    exact this Finset.univ p le_rfl (fun _ => Classical.arbitrary X) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun q hq u hu => h q hq u (fun i => hu i (by simp))
  | @insert i s _ ih =>
    intro q hq u hu
    refine casesName e q (x i) fun r hr t ht =>
      ih r (hr.trans hq) (Function.update u i t) ?_
    intro j hj
    by_cases eq : j = i
    · subst j
      rwa [Function.update_self]
    · rw [Function.update_of_ne eq]
      exact (hu j (by simp [eq,hj])).mono hr

variable [AddCommGroup X]

def group : GroupName B a where
  carrier _ := ⊤
  unit := point e 0
  inv x := x.mix (fun i => point e (-e.symm i))
  mul x y := x.mix (fun i => y.mix (fun j => point e (e.symm i + e.symm j)))

variable {e}

omit [AddCommGroup X] in
theorem At.piece (h : At e p x u) : p ≤ x.piece (e u) :=
  LE.le.trans_eq h (piece_point x u)

theorem At.neg (h : At e p x u) : At e p ((group e).inv x) (-u) := by
  have h' := h.piece.trans (x.mix_at (fun i => point e (-e.symm i)) (e u))
  rw [e.symm_apply_apply] at h'
  exact h'

theorem At.add (hx : At e p x u) (hy : At e p y v) :
    At e p ((group e).mul x y) (u + v) := by
  have h := Test.trans
    (hx.piece.trans (x.mix_at (fun i => y.mix (fun j => point e (e.symm i + e.symm j))) (e u)))
    (hy.piece.trans (y.mix_at (fun j => point e (e.symm (e u) + e.symm j)) (e v)))
  rw [e.symm_apply_apply, e.symm_apply_apply] at h
  exact h

variable (e)

theorem laws (p : B) : (group e).Laws p where
  ext _ _ _ _ _ _ := le_top
  unit_mem := le_top
  inv_mem _ _ _ _ := le_top
  mul_mem _ _ _ _ _ _ := le_top
  inv_congr q _ x y _ h := casesName e q x fun r hr _ hx =>
    hx.neg.eq (hx.move ((hr.trans h).trans_eq (Index.agree_symm _ _))).neg
  mul_congr q _ x y z t _ _ h k := casesName e q x fun r hr _ hx =>
    casesName e r y fun s hs _ hy => by
      have hz := (hx.mono hs).move (((hs.trans hr).trans h).trans_eq (Index.agree_symm _ _))
      have ht := hy.move (((hs.trans hr).trans k).trans_eq (Index.agree_symm _ _))
      exact ((hx.mono hs).add hy).eq (hz.add ht)
  assoc q _ x y z _ _ _ := casesName e q x fun r _ u hx =>
    casesName e r y fun s hs v hy => casesName e s z fun t ht w hz => by
      have hl := (((hx.mono hs).add hy).mono ht).add hz
      rw [add_assoc] at hl
      exact hl.eq ((hx.mono (ht.trans hs)).add ((hy.mono ht).add hz))
  left q _ x _ := casesName e q x fun r _ _ hx => by
    have hl := (pointAt r 0).add hx
    rw [zero_add] at hl
    exact hl.eq hx
  right q _ x _ := casesName e q x fun r _ _ hx => by
    have hr := hx.add (pointAt r 0)
    rw [add_zero] at hr
    exact hr.eq hx
  inverse q _ x _ := casesName e q x fun _ _ _ hx => by
    have hi := hx.neg.add hx
    rw [neg_add_cancel] at hi
    exact hi

theorem abelian (p : B) : (group e).abelian p := by
  refine ⟨laws e p, fun q _ x y _ _ => casesName e q x fun r _ _ hx =>
    casesName e r y fun _ hs _ hy => ?_⟩
  have hl := (hx.mono hs).add hy
  rw [add_comm] at hl
  exact hl.eq (hy.add (hx.mono hs))

end IU1645.TG
end

#print axioms IU1645.TG.casesTuple
#print axioms IU1645.TG.abelian
