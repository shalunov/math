import RR.ModelCellDifferential
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


theorem boundary_pred (p : LocalPred M P) (d l : N M) : LocalPred M (boundary d l P) :=
  fun {_Γ _A i} x => altD (T:=fun z y => Face d l y (i z) ∧ P y) (Num.const _)
    ((faceD _ _ (Num.norm (V.last _)) x.up).and (p (Num.norm (V.last _))))

theorem stokes (p : LocalPred M P) (q : LocalPred M Q) (d l : N M) :
    alt (limit d l) (fun x => P x ∧ derivative d l Q x) ↔
    alt (limit d l) (fun y => boundary d l P y ∧ Q y) := by
  let T := fun x y => P x ∧ (Face d l x y ∧ Q y)
  have v : SeqDef M T := fun x y => (p x).and ((faceD _ _ x y).and (q y))
  have g : SeqDef M (fun y x => T x y) := swapD v
  refine Iff.trans ?_ (Iff.trans (alt_swap v (limit d l) (limit d l)) ?_)
  · apply alt_iff (fun x => (p x).and (deriv_pred q d l x)) (fun x => rowsD v x (Num.const _))
    exact fun x _ => (alt_guard (P:=fun y => Face d l x y ∧ Q y)
      (fun y => (faceD _ _ (Num.const _) y).and (q y)) _ _).symm
  apply alt_iff (fun y => rowsD (F:=fun y x => T x y) g y (Num.const _)) (fun y => (boundary_pred p d l y).and (q y))
  intro y _
  rw [and_comm]
  apply Iff.trans _ (alt_guard (P:=fun x => Face d l x y ∧ P x)
    (fun x => (faceD _ _ x (Num.const _)).and (p x)) (Q y) _)
  by_cases h : Q y
  · simp only [T,h,true_and,and_comm]
  simp only [T,h,false_and,and_false]

def vertex (d l x : N M) := cell d l x ∧ ∀ i, i < d → point (look x i)

theorem vertexD (d l : N M) : LocalPred M (vertex d l) := by
  intro Γ A i t
  apply D.and (cellD _ _ t)
  unfold point;fw

theorem vertex_closed (d l x : N M) : ¬derivative d l (vertex d l) x := by
  intro e
  obtain ⟨y,⟨u,_,a,t⟩,w⟩ := deriv_some (vertexD _ _) e
  obtain ⟨n,r,_⟩ := t.2.1
  have nl : n < l := by
    rcases u.2 _ t.1 with ⟨i,_,b⟩|⟨i,h,b⟩
    · exact (nz (cp_inj (r.symm.trans b)).2).elim
    rwa [(cp_inj (r.symm.trans b)).1]
  let V := fun z => Face d l x z ∧ vertex d l z
  have h (b) (p : b = n ∨ b = S n) : V (changeAt d x a (cp b 0)) := by
    have bl : b ≤ l := by rcases p with rfl|rfl; exact .inr nl; exact Sle.mpr nl
    have c := change_cell (a:=a) u (b:=cp b 0) (.inl ⟨b,bl,rfl⟩)
    refine ⟨⟨u,c,a,t.1,⟨n,r,?_⟩,fun i v f => (away v f _ _).symm⟩,c,fun i v => ?_⟩
    · rw [at_same t.1];exact p.imp (congrArg (fun b => cp b 0)) (congrArg (fun b => cp b 0))
    by_cases m : i = a
    · subst i;rw [at_same t.1,point,hi_cp]
    rw [away v m,t.2.2 i v m];exact w.2 _ v
  have left := h n (.inl rfl)
  have right := h (S n) (.inr rfl)
  have ne : changeAt d x a (cp n 0) ≠ changeAt d x a (cp (S n) 0) := by
    intro a₀
    have y₀ := congrArg (fun z => look z a) a₀
    simp only [at_same t.1] at y₀
    exact ne_of_lt (next n) (cp_inj y₀).1
  apply alt_two (P:=V) (fun z => (faceD _ _ (Num.const _) z).and (vertexD _ _ z))
    (cell_bound left.2.1) (cell_bound right.2.1) ne _ e
  intro z _
  refine ⟨?_,fun p => p.elim (fun h => h.symm ▸ left) (fun h => h.symm ▸ right)⟩
  rintro ⟨⟨_,c,i,v⟩,s⟩
  have b : a = i := by
    apply Classical.byContradiction
    intro f
    have g := (ends t.2.1).1
    rw [v.2.2 _ t.1 f] at g
    exact excl g (s.2 _ t.1)
  subst i
  obtain ⟨k,k₀,b|b⟩ := v.2.1
  · have z₀ := (cp_inj (r.symm.trans k₀)).1
    subst k
    exact .inl (code_eq c.1 left.2.1.1 (fun j l => by
      by_cases e : j = a
      · subst j;rw [at_same l,b]
      rw [away l e,← v.2.2 _ l e]))
  have z₀ := (cp_inj (r.symm.trans k₀)).1
  subst k
  exact .inr (code_eq c.1 right.2.1.1 (fun j l => by
    by_cases e : j = a
    · subst j;rw [at_same l,b]
    rw [away l e,← v.2.2 _ l e]))

end RR.Internal.Cubical
