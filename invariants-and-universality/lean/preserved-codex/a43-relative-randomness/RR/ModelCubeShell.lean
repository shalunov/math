import RR.ModelDiscreteStokes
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


def cap (d l n x : N M) :=
  cell d l x ∧ (∀ i, i < n → edge (look x i)) ∧ ∀ i, i < d → n ≤ i → look x i = cp l 0

theorem capD (d l : N M) (v : Num A j) (w : Num A i) :
    D A (fun z => cap d l (j z) (i z)) := by
  apply D.and (cellD d l w)
  unfold edge;fw

theorem cap_pred (d l n : N M) : LocalPred M (cap d l n) :=
  fun x => capD d l (Num.const _) x

theorem cap_zero (d l : N M) :
    alt (limit d l) (fun x => cap d l 0 x ∧ vertex d l x) := by
  let x := tab d (fun _ => cp l 0)
  have v (i) (a : i < d) : look x i = cp l 0 := look_tab (Rounding.const_in _) a
  have c : cell d l x := ⟨code_tab d (Rounding.const_in _),
    fun i a => .inl ⟨l,refl _,v i a⟩⟩
  apply alt_one (fun i => (cap_pred _ _ _ i).and (vertexD _ _ i)) (cell_bound c)
  intro y _
  refine ⟨fun h => code_eq h.1.1.1 c.1 (fun i a => (h.1.2.2 _ a (zle _)).trans
    (v _ a).symm),?_⟩
  rintro rfl
  exact ⟨⟨c,fun _ a => (nlt (zle _) a).elim,fun i a _ => v i a⟩,c,
    fun i a => by rw [point,v _ a,hi_cp]⟩

def panel (d l n a y : N M) :=
  cell d l y ∧ a < n ∧ (∀ i, i < n → i ≠ a → edge (look y i)) ∧
    ∀ i, i < d → n ≤ i → look y i = cp l 0

theorem cap_edge (v₀ : n ≤ d) (h : cap d l n x) (u : StepAt d x y a) (c : cell d l y) :
    panel d l n a y := by
  have b : a < n := by
    rcases total n a with k|k
    · exact (excl (ends u.2.1).1 (by rw [point,h.2.2 _ u.1 k,hi_cp])).elim
    exact k
  refine ⟨c,b,fun i v e => ?_,fun i v t => ?_⟩
  · rw [← u.2.2 _ (tll v v₀) e]
    exact h.2.1 _ v
  rw [← u.2.2 _ v (by rintro rfl; exact nlt t b)]
  exact h.2.2 _ v t

theorem cap_parent (v : n ≤ d) (u : panel d l n a y) (b : s < l)
    (e : look y a = cp s 0 ∨ look y a = cp (S s) 0) :
    Face d l (changeAt d y a (cp s 1)) y ∧ cap d l n (changeAt d y a (cp s 1)) := by
  have c := change_cell (a:=a) u.1 (.inr ⟨s,b,rfl⟩)
  have i := tll u.2.1 v
  refine ⟨⟨c,u.1,a,i,⟨s,at_same i _ _,e⟩,fun _ k p => away k p _ _⟩,
    c,fun j k => ?_,fun j k p => ?_⟩
  · by_cases q : j = a
    · subst j;rw [edge,at_same i,hi_cp]
    rw [away (tll k v) q];exact u.2.2.1 j k q
  rw [away k (by rintro rfl; exact nlt p u.2.1)]
  exact u.2.2.2 j k p

theorem cap_choices (v : n ≤ d) (h : panel d l n a y) (t : point (look y a))
    (u : Face d l x y ∧ cap d l n x) :
    ∃ s, s < l ∧ (look y a = cp s 0 ∨ look y a = cp (S s) 0) ∧ x = changeAt d y a (cp s 1) := by
  obtain ⟨i,e⟩ := u.1.2.2
  have ia : a = i := by
    apply Classical.byContradiction
    intro p
    have f := u.2.2.1 a h.2.1
    rw [e.2.2 _ (tll h.2.1 v) p] at f
    exact excl f t
  subst i
  obtain ⟨s,g,b⟩ := e.2.1
  have w : s < l := by
    rcases u.1.1.2 a e.1 with ⟨_,_,k⟩|⟨r,q,k⟩
    · exact (nz (cp_inj (g.symm.trans k)).2).elim
    exact (cp_inj (g.symm.trans k)).1.symm ▸ q
  refine ⟨s,w,b,code_eq u.1.1.1 (code_tab d (replace_in _ _ _)) ?_⟩
  intro j k
  by_cases p : j = a
  · subst j;rw [at_same k];exact g
  rw [away k p];exact e.2.2 j k p

end RR.Internal.Cubical
