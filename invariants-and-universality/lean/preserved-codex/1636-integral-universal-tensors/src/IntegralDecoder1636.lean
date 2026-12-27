import IntegralBilinear1636

/-! One use of the original named universal square reads all stage
tables simultaneously, including the entire inner output stream. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1631 IU1632 IU1645 Cardinal
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {p : A}

def pair {J : Type} (x y : J) (i : Fin 2) := if i = 0 then x else y
@[simp] theorem pair_zero {J : Type} (x y : J) : pair x y 0 = x := rfl
@[simp] theorem pair_one {J : Type} (x y : J) : pair x y 1 = y := rfl

abbrev SquareHost (A : Type) [CompleteBooleanAlgebra A] := WeakHost A (Fin 2) lam

def decodes (H : SquareHost A) : Prop :=
  ∀ t : Square → Pt A, ∃ g : Lab A (Fin 2) lam lam,
    ∀ u : Square, H.run (fun i => g i (u i)) = t u

theorem assign {H : SquareHost A} (ht : decodes H) (t : ℕ → Key → Key → Pt A) :
    ∃ f g : ℕ → Key → Pt A, ∀ n i j, H.run (pair (f n i) (g n j)) = t n i j := by
  have he : #(ℕ × Key) = #V := by
    rw [mk_prod,lift_id,lift_id,mk_nat,keysize,vsize,aleph0_mul_eq uncountable_lam.le]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  obtain ⟨b,hb⟩ := ht (fun u =>
    t (e.symm (u 0)).1 (e.symm (u 0)).2 (e.symm (u 1)).2)
  refine ⟨fun n i => b 0 (e (n,i)),fun n j => b 1 (e (n,j)),fun n i j => ?_⟩
  have h := hb (pair (e (n,i)) (e (n,j)))
  have ee : (fun k => b k (pair (e (n,i)) (e (n,j)) k)) =
      pair (b 0 (e (n,i))) (b 1 (e (n,j))) := by funext k;fin_cases k <;> rfl
  rw [ee,pair_zero,pair_one,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
  exact h

variable (C : Code (inner A)) (H : SquareHost A)
def raw (i j : Cell) : Row A :=
  C.dec (H.run (pair (Test.atom i.2) (Test.atom j.2)))

def matrix := Cells.clipped (inner A) (raw C H)

theorem decode_cell {x y : Pt A} {a b : V} {z : Row A} {i j : Key}
    (e : H.run (pair x y) = C.enc z)
    (hx : p ≤ x.piece a) (hy : p ≤ y.piece b)
    (hi : p ≤ (inner A).eq ((ord i : ℤ) • z) 0)
    (hj : p ≤ (inner A).eq ((ord j : ℤ) • z) 0) :
    p ≤ (inner A).eq ((matrix C H).value (i,a) (j,b)) z := by
  have he : p ≤ (H.run (pair x y)).agree (H.run (pair (Test.atom a) (Test.atom b))) := by
    refine H.congr _ _ _ fun k => ?_
    fin_cases k
    · exact (Test.atom_at x a).symm ▸ hx
    · exact (Test.atom_at y b).symm ▸ hy
  rw [e] at he
  have hr : p ≤ (inner A).eq (raw C H (i,a) (j,b)) z :=
    (inner A).trans ((inner A).symm (C.dec_congr he)) (C.read z)
  have hv : p ≤ Cells.valid (inner A) (raw C H (i,a) (j,b)) (i,a) (j,b) :=
    le_inf ((inner A).trans ((inner A).scale hr _) hi) ((inner A).trans ((inner A).scale hr _) hj)
  exact (inner A).trans (Cells.clip_on hv) hr

theorem decode_at {f g : Key → Pt A} {i j : Key} {z : Row A}
    (e : H.run (pair (f i) (g j)) = C.enc z)
    (hi : p ≤ (inner A).eq ((ord i : ℤ) • z) 0)
    (hj : p ≤ (inner A).eq ((ord j : ℤ) • z) 0) :
    p ≤ (inner A).eq ((matrix C H).op (atomGen f i) (atomGen g j)) z := by
  refine local_order fun q hq hqp => ?_
  obtain ⟨r,hr,hrq,a,ha⟩ := decideAt (f i) hq
  obtain ⟨s,hs,hsr,b,hb⟩ := decideAt (g j) hr
  have sp := hsr.trans (hrq.trans hqp)
  exact ⟨s,hs,hsr.trans hrq,(inner A).trans
    ((matrix C H).atOp (atom_at (hsr.trans ha)) (atom_at hb))
    ((inner A).trans ((matrix C H).cell _ _)
      (decode_cell C H e (hsr.trans ha) hb (sp.trans hi) (sp.trans hj)))⟩
end IU.Model1636.Integral
