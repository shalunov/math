import PadGroup1645

/-! Global extension of a local integral tensor. Every sort uses the
same Boolean cut, with singleton sorts on its complement. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.Pad
open Cardinal IU1631 IU1632
open scoped Classical
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}
variable (d : Pad B a κ) {p q : B} {T : TensorName B I a}

def tensor (p : B) (T : TensorName B I a) : TensorName B I κ where
  input i := d.group p (T.input i)
  output := d.group p T.output
  op x := cut p (d.E (T.op (fun i => d.D (x i)))) (d.E T.output.unit)

theorem tensor_embeds (p : B) (T : TensorName B I a) : T.embeds (d.tensor p T) p := by
  refine ⟨fun _ => d.E,d.E,fun i => d.group_embeds p _,d.group_embeds p _,?_⟩
  intro q h x _
  change q ≤ (d.E _).agree (cut p (d.E (T.op (fun i => d.D (d.E (x i))))) _)
  simp only [d.ED]
  exact h.trans ((cut_on _ _ _).trans_eq (Index.agree_symm _ _))

theorem track_op (ht : T.Laws p) (h : q ≤ p) {x : I → Val B κ} {u : I → Val B a}
    (hx : ∀ i, d.Tracks (T.input i) q (x i) (u i)) :
    d.Tracks T.output q ((d.tensor p T).op x) (T.op u) := by
  have hmem : T.typed q u := fun i => (hx i).mem
  have hd : T.typed q (fun i => d.D (x i)) :=
    fun i => (ht.inputs i).1.ext q h _ _ (hx i).mem
      ((hx i).decode.trans_eq (Index.agree_symm _ _))
  refine ⟨ht.mem _ h _ hmem,Test.trans (h.trans (cut_on _ _ _)) ?_⟩
  rw [d.E_agree]
  exact ht.congr q h _ _ hd hmem (fun i => (hx i).decode)

theorem track_update {x : I → Val B κ} {u : I → Val B a}
    (hx : ∀ i, d.Tracks (T.input i) q (x i) (u i)) {i : I} {y : Val B κ} {v : Val B a}
    (hy : d.Tracks (T.input i) q y v) :
    ∀ j, d.Tracks (T.input j) q (Function.update x i y j) (Function.update u i v j) := by
  intro j
  by_cases e : j = i
  · subst j
    simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne e] using hx j

theorem tensor_laws (ht : T.Laws p) : (d.tensor p T).Laws ⊤ where
  inputs i := d.group_abelian (ht.inputs i)
  out := d.group_abelian ht.out
  mem := by
    intro q _ x hx
    exact d.global_has ht.out.1 (d.track_op ht inf_le_right (fun i => d.track_on (hx i)))
      (inf_le_right.trans (cut_off _ _ _))
  congr := by
    intro q _ x y hx hy he
    have tx := fun i => d.track_on (hx i)
    have ty := fun i => d.track_on (hy i)
    apply split p
    · exact (d.track_op ht inf_le_right tx).compare (d.track_op ht inf_le_right ty)
        (ht.congr _ inf_le_right _ _ (fun i => (tx i).mem) (fun i => (ty i).mem)
          (fun i => inf_le_left.trans ((he i).trans (d.D_agree _ _))))
    · exact Test.trans (inf_le_right.trans (cut_off _ _ _))
        (inf_le_right.trans ((cut_off _ _ _).trans_eq (Index.agree_symm _ _)))
  additive := by
    intro q _ x hx i y hy
    have tx := fun j => d.track_on (hx j)
    have ty := d.track_on hy
    apply split p
    · have left := d.track_op ht inf_le_right
        (d.track_update tx ((tx i).mul ty (ht.inputs i).1 inf_le_right))
      have right := (d.track_op ht inf_le_right tx).mul
        (d.track_op ht inf_le_right (d.track_update tx ty)) ht.out.1 inf_le_right
      exact left.compare right (ht.additive _ inf_le_right _ (fun j => (tx j).mem) i _ ty.mem)
    · exact Test.trans (inf_le_right.trans (cut_off _ _ _))
        ((d.mul_off T.output inf_le_right _ _).trans_eq (Index.agree_symm _ _))

end IU1645.Pad
end
#print axioms IU1645.Pad.tensor_laws
#print axioms IU1645.Pad.tensor_embeds
