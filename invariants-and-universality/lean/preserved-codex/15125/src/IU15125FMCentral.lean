import IU15125FMDelta

/-! The parts of Freese–McKenzie, Propositions 4.2–4.4 needed for
the centralizer argument. Matrices are closed under all basic operations,
so each comes from a term. No hypothesis on the size of the algebra. -/

namespace InvariantsUniversality.ResidualDetector.Whole
universe u v
noncomputable section

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]
variable {α β γ θ : Congruence σ A} {a b c d : A} {E : Set (Equation σ)}

def CM (α β θ : Congruence σ A) : Prop :=
  ∀ ⦃a b c d⦄, Mat α β a b c d → θ.Rel a b → θ.Rel c d

theorem Mat.cols (h : Mat α β a b c d) : β.Rel a b ∧ β.Rel c d := by
  induction h with
  | row _ => exact ⟨β.refl _, β.refl _⟩
  | col h => exact ⟨h,h⟩
  | app o a b c d _ ih =>
    exact ⟨β.compatible o _ _ (fun i => (ih i).1),β.compatible o _ _ (fun i => (ih i).2)⟩

theorem Mat.transpose (h : Mat α β a b c d) : Mat β α a c b d := by
  induction h with
  | row h => exact .col h
  | col h => exact .row h
  | app o a b c d _ ih => exact .app o _ _ _ _ ih

theorem Mat.flip (h : Mat α β a b c d) : Mat α β b a d c := by
  induction h with
  | row h => exact .row h
  | col h => exact .col (β.symm h)
  | app o a b c d _ ih => exact .app o _ _ _ _ ih

theorem Mat.mono (h : Mat α β a b c d) (e : α ≤ γ) : Mat γ β a b c d := by
  induction h with
  | row h => exact .row (e h)
  | col h => exact .col h
  | app o a b c d _ ih => exact .app o _ _ _ _ ih

open ActualFourTermFunction
local notation "F" => ActualFourTermFunction σ A

theorem CM.symm (hCM : EquationsCongruenceModular E A) (hA : ModelsEquations E A)
    (h : CM α β θ) : CM β α θ := by
  intro a b c d M hab
  let x : Fin 4 → A := ![c,a,b,d]
  let y : Fin 4 → A := ![c,c,d,d]
  let z : Fin 4 → A := ![c,d,d,c]
  let w : Fin 4 → A := ![c,b,b,c]
  have hday (f : F) (hf : dayAlpha.Rel (var 0) f) : θ.Rel (f.val y) (f.val x) := by
    obtain ⟨t,ht⟩ := f.property
    have hm : Mat α β (t.eval z) (t.eval w) (t.eval y) (t.eval x) := by
      apply Mat.term
      intro i
      fin_cases i
      · exact .row (α.refl _)
      · exact M.flip.transpose.flip
      · exact .col (β.symm M.transpose.cols.2)
      · exact .row M.cols.2
    rw [← ht,← ht,← ht,← ht] at hm
    exact h hm ((hf z ⟨rfl,rfl⟩).symm.trans (hf w ⟨rfl,rfl⟩) ▸ θ.refl _)
  have hwalk {f : F}
      (hp : Congruence.JoinPath (dayAlpha (σ:=σ) (A:=A) ⊓ dayBeta) dayGamma (var 0) f) :
      dayAlpha.Rel (var 0) f ∧ θ.Rel c (f.val y) := by
    induction hp with
    | refl => exact ⟨dayAlpha.refl _,θ.refl _⟩
    | @tail f g _ he ih =>
      have hg : dayAlpha.Rel (var 0) g :=
        dayAlpha.trans ih.1 (he.elim (fun k => k.1) (fun k => dayGamma_le_dayAlpha k))
      refine ⟨hg,θ.trans ih.2 ?_⟩
      rcases he with hb | he
      · rw [hb.2 y ⟨rfl,rfl⟩]; exact θ.refl _
      let u : Fin 4 → A := ![c,a,a,d]
      have hu : ∀ i, θ.Rel (x i) (u i) := by
        intro i
        fin_cases i
        · exact θ.refl _
        · exact θ.refl _
        · exact θ.symm hab
        · exact θ.refl _
      have commute (q : F) : θ.Rel (q.val x) (q.val u) := by
        obtain ⟨t,ht⟩ := q.property
        rw [ht,ht]
        exact term_rel _ _ _ _ hu
      have hu' := commute f
      rw [he u rfl] at hu'
      exact θ.trans (hday f ih.1)
        (θ.trans hu' (θ.trans (θ.symm (commute g)) (θ.symm (hday g hg))))
  exact (hwalk (actual_day_path hA hCM)).2

theorem CM.of_inf_le [IsModularLattice (Congruence σ A)]
    (hle : α ⊓ β ≤ θ) : CM α β θ := by
  intro a b c d hm h
  have e : ((θ ⊓ β) ⊔ α) ⊓ β = θ ⊓ β :=
    (sup_inf_assoc_of_le α (show θ ⊓ β ≤ β from inf_le_right)).trans
      (sup_eq_left.mpr (le_inf hle inf_le_right))
  have hα : α ≤ (θ ⊓ β) ⊔ α := le_sup_right
  have ht : θ ⊓ β ≤ (θ ⊓ β) ⊔ α := le_sup_left
  have hcd : (((θ ⊓ β) ⊔ α) ⊓ β).Rel c d := by
    exact ⟨((θ ⊓ β) ⊔ α).trans (hα (α.symm hm.transpose.cols.1))
      (((θ ⊓ β) ⊔ α).trans (ht (show (θ ⊓ β).Rel a b from ⟨h,hm.cols.1⟩))
        (hα hm.transpose.cols.2)),hm.cols.2⟩
  rw [e] at hcd
  exact hcd.1

theorem CM.diag {p q : Pair β} (h : CM α β θ) (hd : (diagCon α β).Rel p q) :
    θ.Rel p.val.1 p.val.2 → θ.Rel q.val.1 q.val.2 := by
  intro hp
  change Relation.ReflTransGen _ p q at hd
  induction hd with
  | refl => exact hp
  | tail _ k ih => exact h k ih

theorem CM.sup (h : CM α β θ) (k : CM γ β θ) : CM (α ⊔ γ) β θ := by
  let D := diagCon α β ⊔ diagCon γ β
  have H {x y z w} (e : Mat (α ⊔ γ) β x y z w) :
      D.Rel ⟨(x,y),e.cols.1⟩ ⟨(z,w),e.cols.2⟩ := by
    induction e with
    | @row x y e =>
      change D.Rel ⟨(x,x),β.refl x⟩ ⟨(y,y),β.refl y⟩
      rw [Congruence.sup_rel_iff_actual_join_path] at e
      induction e with
      | refl => exact D.refl _
      | @tail y z _ he ih =>
        refine D.trans ih ?_
        have l : diagCon α β ≤ D := le_sup_left
        have r : diagCon γ β ≤ D := le_sup_right
        rcases he with ha|hg
        · exact l (Relation.ReflTransGen.single (Mat.row ha))
        · exact r (Relation.ReflTransGen.single (Mat.row hg))
    | col h => exact D.refl _
    | app o x y z w h ih =>
      exact D.compatible o (fun i => ⟨(x i,y i),(h i).cols.1⟩)
        (fun i => ⟨(z i,w i),(h i).cols.2⟩) ih
  have K {p q : Pair β} (hd : D.Rel p q) (hp : θ.Rel p.val.1 p.val.2) :
      θ.Rel q.val.1 q.val.2 := by
    have e := (Congruence.sup_rel_iff_actual_join_path _ _).mp hd
    clear hd
    induction e with
    | refl => exact hp
    | tail _ he ih => exact he.elim (fun a => h.diag a ih) (fun b => k.diag b ih)
  intro a b c d hm
  exact K (H hm)

theorem CM.mono (h : CM α β θ) (hle : γ ≤ α) : CM γ β θ :=
  fun _ _ _ _ hm => h (hm.mono hle)

theorem CM.sup_ker [IsModularLattice (Congruence σ A)] (h : CM α β θ) :
    CM (α ⊔ θ) β θ := h.sup (CM.of_inf_le inf_le_left)


variable {B : Type u} [AlgebraOf σ B]

def imageCon (p : Hom σ A B) (hp : Function.Surjective p.toFun)
    (γ : Congruence σ A) (hle : p.ker ≤ γ) : Congruence σ B where
  Rel x y := γ.Rel (Function.surjInv hp x) (Function.surjInv hp y)
  refl _ := γ.refl _
  symm h := γ.symm h
  trans h k := γ.trans h k
  compatible o x y h := by
    have e (w : Fin (σ.arity o) → B) :
        γ.Rel (Function.surjInv hp (AlgebraOf.eval o w))
          (AlgebraOf.eval o (fun i => Function.surjInv hp (w i))) := by
      apply hle
      change p.toFun _ = p.toFun _
      rw [Function.surjInv_eq hp,p.preserves]
      simp only [Function.surjInv_eq]
    exact γ.trans (e x) (γ.trans (γ.compatible o _ _ h) (γ.symm (e y)))

theorem imageCon_iff (p : Hom σ A B) (hp : Function.Surjective p.toFun)
    (γ : Congruence σ A) (hle : p.ker ≤ γ) (x y : A) :
    (imageCon p hp γ hle).Rel (p.toFun x) (p.toFun y) ↔ γ.Rel x y := by
  have k (x : A) : γ.Rel (Function.surjInv hp (p.toFun x)) x := hle (Function.surjInv_eq hp _)
  exact ⟨fun h => γ.trans (γ.symm (k x)) (γ.trans h (k y)),
    fun h => γ.trans (k x) (γ.trans h (γ.symm (k y)))⟩

theorem CM.push (p : Hom σ A B) (hp : Function.Surjective p.toFun)
    (δ ε : Congruence σ B) (h : CM (pull p δ) (pull p ε) p.ker) : C δ ε := by
  have liftMat {a b c d} (m : Mat δ ε a b c d) :
      ∃ x y z w, Mat (pull p δ) (pull p ε) x y z w ∧
        p.toFun x = a ∧ p.toFun y = b ∧ p.toFun z = c ∧ p.toFun w = d := by
    induction m with
    | @row a b h =>
      obtain ⟨x,rfl⟩ := hp a
      obtain ⟨y,rfl⟩ := hp b
      exact ⟨x,x,y,y,.row h,rfl,rfl,rfl,rfl⟩
    | @col a b h =>
      obtain ⟨x,rfl⟩ := hp a
      obtain ⟨y,rfl⟩ := hp b
      exact ⟨x,y,x,y,.col h,rfl,rfl,rfl,rfl⟩
    | app o a b c d _ ih =>
      choose x y z w m hx hy hz hw using ih
      refine ⟨_,_,_,_,.app o x y z w m,?_,?_,?_,?_⟩
      all_goals rw [p.preserves]
      · exact congrArg _ (funext hx)
      · exact congrArg _ (funext hy)
      · exact congrArg _ (funext hz)
      · exact congrArg _ (funext hw)
  intro a b c d hm he
  obtain ⟨x,y,z,w,m,rfl,rfl,rfl,rfl⟩ := liftMat hm
  exact h m he

end
end InvariantsUniversality.ResidualDetector.Whole
