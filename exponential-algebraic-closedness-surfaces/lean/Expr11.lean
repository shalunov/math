module
public import Real11
@[expose] public section
noncomputable section
namespace EAC.ResultI.Count.HP.Path.RealSigns

variable {α β : Type} {A : Params β} {U : Set (α → ℂ)} {k : β → α}

def Pair (A : Params β) (f : β → ℂ) :=
  A.test (fun x => (f x).re) ∧ A.test (fun x => (f x).im)

def Inputs (U : Set (α → ℂ)) (A : Params β) (k : β → α) :=
  ∀ v ∈ U, Pair A (fun x => v (k x))

theorem expr {e : α → ℂ} (he : Expr false U e) (hk : Inputs U A k) :
    Frac A (fun x => (e (k x)).re) ∧ Frac A (fun x => (e (k x)).im) := by
  induction he with
  | var hv => exact ⟨regular (hk _ hv).1,regular (hk _ hv).2⟩
  | const c => exact ⟨regular (A.const _),regular (A.const _)⟩
  | add _ _ i j => exact ⟨i.1.add j.1,i.2.add j.2⟩
  | mul _ _ i j =>
    simp only [Complex.mul_re,Complex.mul_im]
    exact ⟨(i.1.mul j.1).sub (i.2.mul j.2),(i.1.mul j.2).add (i.2.mul j.1)⟩
  | div _ _ i j =>
    have d := (j.1.mul j.1).add (j.2.mul j.2)
    simp only [Complex.div_re,Complex.div_im,Complex.normSq_apply]
    exact ⟨((i.1.mul j.1).div d).add ((i.2.mul j.2).div d),
      ((i.2.mul j.1).div d).sub ((i.1.mul j.2).div d)⟩
  | re _ i => exact ⟨i.1,regular (A.const 0)⟩
  | log h => cases h

theorem eq_atom {f g : α → ℂ} (hf : Expr false U f) (hg : Expr false U g) (hk : Inputs U A k) :
    Semi A (fun x => f (k x) = g (k x)) :=
  (((expr hf hk).1.eq (expr hg hk).1).conj ((expr hf hk).2.eq (expr hg hk).2)).congr
    fun _ => Complex.ext_iff.symm

def two (A : Params β) : Params ((β × ℝ) × ℝ) := up (up A)
def fresh (x : (β × ℝ) × ℝ) : ℂ := ⟨x.1.2,x.2⟩

theorem Pair.old {f : β → ℂ} (h : Pair A f) :
    Pair (two A) (fun x => f x.1.1) :=
  ⟨Poly.coeff (A := up A) (Poly.coeff h.1),Poly.coeff (A := up A) (Poly.coeff h.2)⟩

theorem Pair.fresh (A : Params β) : Pair (two A) fresh :=
  ⟨Poly.coeff (A := up A) (Poly.var (A := A)),Poly.var⟩

theorem two_projection (proj : ScalarProjection) (P : β → ℂ → Prop)
    (h : Semi (two A) (fun x => P x.1.1 (fresh x))) :
    Semi A (fun x => ∃ z, P x z) := by
  apply (proj A (proj (up A) h)).congr
  intro x
  constructor
  · rintro ⟨a,b,hz⟩
    exact ⟨⟨a,b⟩,hz⟩
  rintro ⟨⟨a,b⟩,hz⟩
  exact ⟨a,b,hz⟩

end EAC.ResultI.Count.HP.Path.RealSigns
end
