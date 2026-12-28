import IU4101SyncMeet
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU16410 IU823FO IU4101CodedForce IU4102 IU4103
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem

/-- A scheduled Boolean trace read from the same filter as the raw input. -/
theorem reads_eval (H : ZF M.obj) {P G E L At T A X B x : M.obj}
    (me : IU4101.Matrix M.omega E) (ml : IU4101.Matrix M.omega L)
    (fr : Frame P G) (fil : DirectedFilter P G X)
    (ev : ∀ n : M.obj, n ∈ M.omega → ∀ p, IU4102.val A n p ↔ NorTruth P G E T A n p)
    (atom : ∀ n p, IU4102.val T n p ↔ n ∈ M.omega ∧ p ∈ P ∧
      ∃ j, IU4102.val L n j ∧ IU4102.val At j p)
    (down : ∀ j p q, j ∈ M.omega → p ∈ P → q ∈ P → Below G q p →
      IU4102.val At j p → IU4102.val At j q)
    (real : ∀ j, j ∈ M.omega → (row B j x ↔ ∃ p, p ∈ X ∧ IU4102.val At j p))
    (hit : Hits X (Decision E T A)) :
    ∃ S, IU4101.Eval M.omega B E L x S ∧
      ∀ n, n ∈ S ↔ n ∈ M.omega ∧ ∃ p, p ∈ X ∧ IU4102.val A n p := by
  have tDown (n p q : M.obj) (nw : n ∈ M.omega) (pp : p ∈ P) (qp : q ∈ P)
      (le' : Below G q p) (tp : IU4102.val T n p) : IU4102.val T n q := by
    obtain ⟨_,_,j,nj,jp⟩ := (atom n p).mp tp
    exact (atom n q).mpr ⟨nw,qp,j,nj,down j p q (IU4101.matrixType ml nj).2 pp qp le' jp⟩
  obtain ⟨U,S,ur,sr,eq⟩ := filter_eval_scheduled H fr me fil ev tDown (fun n nw => hit ⟨n,nw⟩)
  refine ⟨S,⟨fun n ns => ((sr n).mp ns).1,fun n nw => ?_⟩,sr⟩
  have hu : n ∈ U ↔ ∃ j, IU4102.val L n j ∧ row B j x := by
    constructor
    · intro nu
      obtain ⟨_,p,px,pt⟩ := (ur n).mp nu
      obtain ⟨_,_,j,nj,jp⟩ := (atom n p).mp pt
      exact ⟨j,nj,(real j (IU4101.matrixType ml nj).2).mpr ⟨p,px,jp⟩⟩
    · rintro ⟨j,nj,jx⟩
      obtain ⟨p,px,jp⟩ := (real j (IU4101.matrixType ml nj).2).mp jx
      exact (ur n).mpr ⟨nw,p,px,(atom n p).mpr ⟨nw,fil.1 p px,j,nj,jp⟩⟩
  exact (eq n nw).trans (and_congr_left fun _ => not_congr hu)

end IU4101Sync
