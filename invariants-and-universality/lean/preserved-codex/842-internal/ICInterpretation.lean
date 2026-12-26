import ICPlus

/-! Comparison of the pure formula with its mathematical reading. This
is a statement equivalence, independent of the existence proof. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

def probability (z w : V) (D : V → Prop) (X m : V) :=
  countablyAdditive z w D m ∧ ∃ u, one z w u ∧ G m X u
def positive (z X m : V) := ∃ r, G m X r ∧ sub z r ∧ r ≠ z
def interpreted (h : ZF z w) (C Y q κ : V) :=
  (∃ R, pushCompleted z w C Y q R ∧ leM R κ ∧
    ∀ m, pushCompleted z w C Y q m → leM m κ → leM m R) ∧
  (∀ τ, probability z w (allY Y) Y τ →
    (¬∃ m, pushCompleted z w C Y q m ∧ leM m τ ∧ positive z Y m) →
    ∀ ρ ε, probability z w (bor w C) C ρ → rounded z w ε → sub z ε → ε ≠ z →
      ∃ k a r s u, compactCover w C k ∧ G ρ k r ∧
        (cut z w s ∧ ∀ p : Q h, p.below s ↔ addQ r ε p) ∧
        one z w u ∧ sub u s ∧ u ≠ s ∧
        (∀ y, e y a ↔ ∃ x, e x k ∧ G q x y) ∧ G τ a z)
def Interpretation : Prop :=
  ∀ (M : Type u) [L.Structure M] (z w : M) (h : ZF z w),
    fullAD z w → ∀ C Y q κ : M, (∀ x, e x C ↔ sub x w) →
      fn q (members C) (members Y) → ontoCount w Y q →
      probability z w (allY Y) Y κ → interpreted h C Y q κ

namespace ZF
variable (h : ZF z w) {Y C q κ τ : V}
include h

theorem probability_iff {D : V → Prop} {X m : V} (F : Field w X D) :
    prob z w D X m ↔ probability z w D X m :=
  and_congr_left fun _ => h.law_iff_countablyAdditive F

theorem singular_iff (fq : fn q (members C) (members Y)) :
    (∀ m, rep z w C Y q m → leM m τ → G m Y z) ↔
    ¬ ∃ m, pushCompleted z w C Y q m ∧ leM m τ ∧ positive z Y m := by
  constructor
  · rintro sing ⟨m,pm,mt,r,mr,_,nz⟩
    have rm := (h.rep_iff_pushCompleted fq).mpr pm
    exact nz (rm.1.1.unique mr (sing m rm mt) (.refl _))
  · intro sing m rm mt
    by_contra no
    have pos := (h.positiveMass_iff (h.fullField Y) rm.1).mpr
      (fun allz => no (allz _ (.refl _)))
    exact sing ⟨m,(h.rep_iff_pushCompleted fq).mp rm,mt,pos⟩

theorem comparison_iff (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) :
    comparison z w C Y q κ ↔ interpreted h C Y q κ := by
  unfold comparison interpreted
  apply and_congr
  · simp only [h.rep_iff_pushCompleted fq]
  constructor
  · intro av τ pt nt ρ ε pr re _ ne
    have lr := (h.probability_iff (h.borelField C)).mpr pr
    have ce := h.cut_iff_rounded.mpr re
    obtain ⟨k,a,r,s,u,ck,kr,add,un,us,neq,im,ta⟩ :=
      av τ ((h.probability_iff (h.fullField Y)).mpr pt) ((h.singular_iff fq).mpr nt)
        ρ ε lr ce ne
    exact ⟨k,a,r,s,u,(h.compact_iff_finiteCover cantor).mp ck,kr,
      (h.plus_iff_rational (lr.1.1.typed kr).2 ce).mp add,un,us,neq,im,ta⟩
  · intro av τ pt nt ρ ε pr ce ne
    obtain ⟨k,a,r,s,u,ck,kr,add,un,us,neq,im,ta⟩ :=
      av τ ((h.probability_iff (h.fullField Y)).mp pt) ((h.singular_iff fq).mp nt)
        ρ ε ((h.probability_iff (h.borelField C)).mp pr) (h.cut_iff_rounded.mp ce)
          (fun _ u => (h.empty _ u).elim) ne
    exact ⟨k,a,r,s,u,(h.compact_iff_finiteCover cantor).mpr ck,kr,
      (h.plus_iff_rational (pr.1.1.typed kr).2 ce).mpr add,un,us,neq,im,ta⟩
end ZF

theorem printed_iff_interpretation : Printed.{u} ↔ Interpretation.{u} := by
  rw [printed_def]
  constructor
  · intro p M S z w h ad C Y q κ cantor fq count pk
    exact (h.comparison_iff cantor fq).mp (p M z w h (h.AD_iff_fullAD.mpr ad)
      C Y q κ cantor fq count ((h.probability_iff (h.fullField Y)).mpr pk))
  · intro p M S z w h ad C Y q κ cantor fq count pk
    exact (h.comparison_iff cantor fq).mpr (p M z w h (h.AD_iff_fullAD.mp ad)
      C Y q κ cantor fq count ((h.probability_iff (h.fullField Y)).mp pk))

end IU842
