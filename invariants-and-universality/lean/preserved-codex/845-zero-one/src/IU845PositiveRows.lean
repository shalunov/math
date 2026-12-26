import IU845IteratedEquality
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000


namespace ZF
variable (h : ZF z w)
include h

theorem strict845 (pm : prob z w (allY C) C m)
    (fu : unit845 h C F) (wp : weighted845 z w C m F p) (zero : mass h p C = 0) :
    ∃ A, sub A C ∧ mass h m A = 0 ∧ ∀ x, e x C → ¬e x A → mass h F x = 0 := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨s,fs,ps⟩ := h.feeSeries
  obtain ⟨f,ff,pf⟩ := h.assign w
    (fun i a => ∀ x, e x a ↔ e x C ∧ ∀ r t, G s i r → G F x t → sub r t)
    (by fm) (allY C) (by
      intro i ni
      obtain ⟨a,pa⟩ := h.sep C (fun x => ∀ r t, G s i r → G F x t → sub r t) (by fm)
      exact ⟨a,pa,fun _ pb => h.ext fun x => (pb x).trans (pa x).symm⟩)
    (fun _ _ _ pa x xa => ((pa x).mp xa).1)
  have eq {i a x : V} (ia : G f i a) (d : NN h) (di : d.val = i) :
      e x a ↔ e x C ∧ d.fee ≤ mass h F x := by
    subst i
    rw [((pf _ _).mp ia).2]
    constructor
    · exact fun ⟨xc,le⟩ => ⟨xc,le _ _ (ps d) (h.point845 fu.1 xc)⟩
    rintro ⟨xc,le⟩
    refine ⟨xc,?_⟩
    intro r t ir xt
    rw [fs.unique ir (ps d) d.nat,fu.1.unique xt (h.point845 fu.1 xc) xc]
    exact le
  obtain ⟨A,pa⟩ := h.sep C (fun x => ∃ i a, N w i ∧ G f i a ∧ e x a) (by fm)
  have ac : sub A C := fun x xa => ((pa x).mp xa).1
  have un : unionSeq w f A := fun x => (pa x).trans (and_iff_right_of_imp
    fun ⟨_,_,_,ia,xa⟩ => (ff.typed ia).2 _ xa)
  refine ⟨A,ac,h.zeroUnion pm.1 ff un ac ?_,?_⟩
  · intro i a ia
    let d : NN h := ⟨i,(ff.typed ia).1⟩
    have bd := (h.downEq845 pm.1 fu.1 wp.1).mp wp.2.2 a (ff.typed ia).2 d.fee
      fun x xa => ((eq ia d rfl).mp xa).2
    have v := bd.trans ((h.massMono wp.1 (ff.typed ia).2 (.refl _)).trans zero.le)
    have pos : d.fee ≠ 0 := by
      have lt : (0 : Q h) < d.unitFee := (Q.positive _).mpr zero_lt_one
      exact (lt_of_eq_of_lt Mass.realZero.symm (Mass.realLt lt)).ne'
    by_contra no
    exact Mass.prodPositive no pos (le_antisymm v (Mass.nn _))
  intro x xc nx
  apply le_antisymm _ (Mass.nn _)
  apply NN.squeeze
  intro d
  rw [zero_add]
  apply le_of_not_ge
  intro le
  obtain ⟨a,ia⟩ := ff.val d.nat
  exact nx ((un x).mpr ⟨_,a,d.nat,ia,(eq ia d rfl).mpr ⟨xc,le⟩⟩)

theorem iterNull845 (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (pm : prob z w (allY C) C m) (pn : prob z w (allY C) C n)
    (it : iter845 h C R m n p) (ac : sub A C) :
    (∃ F, rows845 C R n A F ∧ (∀ x, e x C → mass h F x = 0)) →
    mass h p A = 0 := by
  rintro ⟨F,rf,zero⟩
  have fu := h.rowsUnit845 pn rf
  obtain ⟨q,wq⟩ := h.weight845 ad cantor pm.1 fu
  have bd := (h.upEq845 pm.1 fu.1 wq.1).mp wq.2.1 C (.refl _) 0
    fun x xc => (zero x xc).le
  rw [Mass.prodZero] at bd
  rw [it.2 _ ac _ _ rf wq]
  exact le_antisymm bd (Mass.nn _)

end ZF
end
end IU842
