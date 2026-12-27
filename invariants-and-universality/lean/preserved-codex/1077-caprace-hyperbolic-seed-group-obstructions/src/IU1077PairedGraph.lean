import IU1077SeedTorsion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

/-- The a and b vertices after pairing the chambers along ac. -/
abbrev Pt := (E ⧸ V.a.K) ⊕ (E ⧸ V.b.K)
def va (g : E) : Pt := .inl (QuotientGroup.mk g)
def vb (g : E) : Pt := .inr (QuotientGroup.mk g)
def base : Ray → Pt
  | ab g => va g
  | ba g => vb g
  | bb _ c => vb c.out

theorem shiftA {g h : E} (he : g⁻¹*h ∈ V.a.K) : va g = va h :=
  congrArg Sum.inl (QuotientGroup.eq.mpr he)
theorem shiftB {g h : E} (he : g⁻¹*h ∈ V.b.K) : vb g = vb h :=
  congrArg Sum.inr (QuotientGroup.eq.mpr he)
theorem va_flip (g i) : va (flip g i) = va g := by
  symm; apply shiftA; rw [Straight.flip,inv_mul_cancel_left]; exact ⟨_,a_fixed i⟩

@[simp] theorem base_bb (i g) : base (bb i (tag i g)) = vb g :=
  shiftB ((Edge.bc i).lo (QuotientGroup.eq.mp (Quotient.out_eq (tag i g))))

theorem turn_pts {d e t : Ray} (a : Turn d e t) :
    base d = base e ∧ base t = base (J d) ∧ base (J t) = base (J e) := by
  cases a <;> simp only [Jbb,base_bb] <;> simp [base,J,va_flip]

def Nbr (u v : Pt) : Prop := ∃ d, base d = u ∧ base (J d) = v
variable {u v w : Pt} {m n : ℕ}

theorem Nbr.symm (h : Nbr u v) : Nbr v u := by
  obtain ⟨d,rfl,rfl⟩ := h
  exact ⟨J d,rfl,by rw [JJ]⟩

inductive Steps : Pt → Pt → ℕ → Prop where
  | nil (v : Pt) : Steps v v 0
  | cons {u v w : Pt} {n : ℕ} : Nbr u v → Steps v w n → Steps u w (n+1)

theorem Nbr.one (h : Nbr u v) : Steps u v 1 := .cons h (.nil _)
theorem Steps.add (h : Steps u v m) (k : Steps v w n) : Steps u w (m+n) := by
  induction h with
  | nil => rwa [zero_add]
  | cons a _ ih => rw [Nat.succ_add]; exact .cons a (ih k)
theorem Steps.rev (h : Steps u v m) : Steps v u m := by
  induction h with
  | nil => exact .nil _
  | cons a _ ih => exact ih.add a.symm.one

def Reach (u v : Pt) := ∃ n, Steps u v n
theorem Reach.refl (v) : Reach v v := ⟨0,.nil v⟩
theorem Reach.symm (h : Reach u v) : Reach v u := h.elim fun _ p => ⟨_,p.rev⟩
theorem Reach.trans (h : Reach u v) (k : Reach v w) : Reach u w :=
  h.elim fun _ p => k.elim fun _ q => ⟨_,p.add q⟩
theorem acrossAB (g) : Reach (va g) (vb g) := ⟨1,(Nbr.one ⟨ab g,rfl,rfl⟩)⟩

theorem connectedA (g : E) : ∀ h : E, Reach (va h) (va (h*g)) := by
  have hg : g ∈ closure (Set.range gen) := by rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    intro h
    have k : gen i ∈ V.a.K ∨ gen i ∈ V.b.K := by
      cases i with
      | T => exact Or.inl ⟨_,dihedral_gen .T⟩
      | R => exact Or.inl ⟨_,dihedral_gen .R⟩
      | X => exact Or.inr ⟨_,heisenberg_gen .X⟩
      | Y => exact Or.inr ⟨_,heisenberg_gen .Y⟩
      | Z => exact Or.inr ⟨_,heisenberg_gen .Z⟩
    rcases k with k|k
    · rw [← shiftA (g := h) (h := h*gen i) (by rwa [inv_mul_cancel_left])]
      exact .refl _
    have e := shiftB (g := h) (h := h*gen i) (by rwa [inv_mul_cancel_left])
    exact (acrossAB h).trans (e.symm ▸ (acrossAB (h*gen i)).symm)
  | one => intro h; rw [mul_one]; exact .refl _
  | mul a b _ _ p q => intro h; rw [← mul_assoc]; exact (p _).trans (q _)
  | inv a _ p => intro h; simpa only [inv_mul_cancel_right] using (p (h*a⁻¹)).symm

theorem chartPt (u : Pt) : ∃ g, u = va g ∨ u = vb g := by
  rcases u with c|c
  · obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective c; exact ⟨g,Or.inl rfl⟩
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective c; exact ⟨g,Or.inr rfl⟩
theorem connected (u v : Pt) : Reach u v := by
  have all (x : Pt) : Reach (va 1) x := by
    obtain ⟨g,h⟩ := chartPt x
    have t := connectedA g 1
    rw [one_mul] at t
    rcases h with rfl|rfl
    · exact t
    exact t.trans (acrossAB _)
  exact (all u).symm.trans (all v)

end
end IU1077.Cap.Development.Radial
