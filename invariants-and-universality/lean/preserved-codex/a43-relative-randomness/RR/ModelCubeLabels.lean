import RR.ModelCubeBoundary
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


def Subcell (d x y : N M) := ∀ i, i < d →
  look x i = look y i ∨ EndAt (look x i) (look y i)

def Cross (d l : N M) (F : N M → N M → Prop) (i x : N M) :=
  ∃ y z, cell d l y ∧ cell d l z ∧ Subcell d x y ∧ Subcell d x z ∧ F i y ∧ ¬F i z

def Sides (d l : N M) (F : N M → N M → Prop) :=
  ∀ i, i < d → ∀ x, cell d l x →
    (look x i = cp 0 0 → ¬F i x) ∧ (look x i = cp l 0 → F i x)

theorem subD (d : N M) : SeqDef M (Subcell d) := by
  intro Γ A i j v w
  unfold Subcell EndAt;fw

theorem crossD (f : SeqDef M F) (d l : N M) : SeqDef M (Cross d l F) := by
  intro Γ A i j v w
  apply D.exN
  apply D.exN
  have a := (Num.norm (V.last A)).up
  have b := Num.norm (V.last A.up)
  exact (cellD _ _ a).and ((cellD _ _ b).and ((subD _ w.up.up a).and ((subD _ w.up.up b).and
    ((f v.up.up a).and (f v.up.up b).neg))))

theorem sub_refl (d x : N M) : Subcell d x x := fun _ _ => .inl rfl

theorem sub_trans (a : Subcell d x y) (b : Subcell d y z) : Subcell d x z := by
  intro i h
  rcases a i h with u|u
  · rw [u];exact b _ h
  rcases b i h with v|v
  · rw [← v];exact .inr u
  exact (excl (ends v).1 (ends u).2).elim

theorem sub_face (a : Face d l x y) : Subcell d x y := by
  obtain ⟨j,b⟩ := a.2.2
  intro i h
  by_cases r : i = j
  · subst i;exact .inr b.2.1
  exact .inl (b.2.2 i h r)

theorem sub_fixed (a : Subcell d x y) (b : n < d) (e : look x n = cp s 0) :
    look y n = cp s 0 := by
  rcases a n b with u|u
  · exact u.symm.trans e
  exact (excl (ends u).1 (by rw [point,e,hi_cp])).elim

theorem cross_up (a : Subcell d x y) (c : Cross d l F n y) : Cross d l F n x := by
  obtain ⟨z,w,p,q,b,r,e⟩ := c
  exact ⟨z,w,p,q,sub_trans a b,sub_trans a r,e⟩

theorem cross_interior (s : Sides d l F) (a : n < d) (c : Cross d l F n x) :
    ¬(look x n = cp 0 0 ∨ look x n = cp l 0) := by
  obtain ⟨z,w,p,q,b,r,e,t⟩ := c
  rintro (h|h)
  · exact (s _ a _ p).1 (sub_fixed b a h) e
  exact t ((s _ a _ q).2 (sub_fixed r a h))

theorem cap_cut (s : Sides d l F) (h : n < d) (b : 0 < l)
    (c : ∀ i, i < n → Cross d l F i y) :
    (boundary d l (cap d l (S n)) y ∧ F n y) ↔ cap d l n y := by
  refine ⟨?_,fun t => ⟨boundary_right h b t,(s n h y t.1).2 (t.2.2 n h (refl _))⟩⟩
  rintro ⟨v,t⟩
  obtain ⟨a,u,e⟩ := boundary_panel (Sle.mpr h) v
  rcases ltS.mp u.2.1 with rfl|r
  · refine ⟨u.1,fun i j => u.2.2.1 i (ltS.mpr (.inr j))
      (fun k => ir _ (k ▸ j)),fun i j k => ?_⟩
    rcases k with rfl|k
    · exact e.resolve_left (fun g => (s _ h _ u.1).1 g t)
    exact u.2.2.2 _ j (Sle.mpr k)
  exact (cross_interior s (llt (.inr r) h) (c a r) e).elim

end RR.Internal.Cubical
