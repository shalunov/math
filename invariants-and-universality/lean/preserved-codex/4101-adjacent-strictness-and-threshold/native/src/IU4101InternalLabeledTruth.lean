import IU4101InternalFilterTruth
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

theorem atom_graph (H : ZF V) (w P L At : V) :
    ∃ T : V, ∀ n p : V, val T n p ↔ n ∈ w ∧ p ∈ P ∧
      ∃ j : V, val L n j ∧ val At j p := by
  apply truth_relation H w P (fun n p => ∃ j : V, val L n j ∧ val At j p)
    (ex (both (valF 6 2 0) (valF 7 0 1))) (push L fun _ => At)
  intros
  simp only [exS,andS,valS,push]

theorem eval_realized_point (H : ZF V) {P G w E L At F B x : V}
    (matrixE : IU4101.Matrix w E) (matrixL : IU4101.Matrix w L)
    (wf : IU4101.Founded w E) (frame : Frame P G) (filter : DirectedFilter P G F)
    (atomsDown : ∀ j p q : V, j ∈ w → p ∈ P → q ∈ P →
      Below G q p → val At j p → val At j q)
    (realized : ∀ j : V, j ∈ w → (row B j x ↔ ∃ p : V, p ∈ F ∧ val At j p))
    (meet : ∀ D : V, Dense P G D → ∃ p : V, p ∈ F ∧ p ∈ D) :
    ∃ t : V, IU4101.Eval w B E L x t := by
  obtain ⟨T,ht⟩ := atom_graph H w P L At
  obtain ⟨X,hX⟩ := boolean_eval H matrixE wf P G T
  have tDown (n p q : V) (nw : n ∈ w) (pp : p ∈ P) (qp : q ∈ P) (qp' : Below G q p) (v : val T n p) :
      val T n q := by
    obtain ⟨_,_,j,nj,hj⟩ := (ht n p).mp v
    exact (ht n q).mpr ⟨nw,qp,j,nj,atomsDown j p q (IU4101.matrixType matrixL nj).2 pp qp qp' hj⟩
  obtain ⟨A,S,hA,hS,he⟩ := filter_eval H frame matrixE filter hX tDown meet
  refine ⟨S,fun n h => ((hS n).mp h).1,?_⟩
  intro n nw
  have hit : n ∈ A ↔ ∃ j : V, val L n j ∧ row B j x := by
    constructor
    · intro ha
      obtain ⟨_,p,pF,tn⟩ := (hA n).mp ha
      obtain ⟨_,_,j,nj,hp⟩ := (ht n p).mp tn
      exact ⟨j,nj,(realized j (IU4101.matrixType matrixL nj).2).mpr ⟨p,pF,hp⟩⟩
    · rintro ⟨j,nj,hb⟩
      obtain ⟨p,pF,at'⟩ := (realized j (IU4101.matrixType matrixL nj).2).mp hb
      exact (hA n).mpr ⟨nw,p,pF,(ht n p).mpr ⟨nw,filter.1 p pF,j,nj,at'⟩⟩
  exact (he n nw).trans (and_congr_left fun _ => not_congr hit)

end IU4101CodedForce
