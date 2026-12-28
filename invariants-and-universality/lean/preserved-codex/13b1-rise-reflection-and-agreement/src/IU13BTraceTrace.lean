import IU13BTraceCone

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000


open IU13B2.Dyadic.Cross IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Projective.SyntaxTree
variable {T' B' W' : (extension L g).obj}

theorem exact_cone (h₀ : Pairing M h) (l : Evaluator L h M.empty (M.succ M.one) M.empty U)
    (top : ∀ V, (extension L g).mem V T' ↔ CantorOpen (extension L g) V)
    (sigma : Generated (extension L g) ((extension L g).power (extension L g).omega) T' B')
    (m : (extension L g).mem W' B')
    (k : ∀ x y, real M x → real M y →
      (extension L g).atPair (g.name f) (check L g x) (check L g y) →
      ((extension L g).mem (check L g x) W' ↔ M.atPair A x y)) :
    ∃ r, real (extension L g) (g.name r) ∧
      (∀ x, real (extension L g) x →
        ((extension L g).atPair (g.name U) (g.name r) x ↔ (extension L g).mem x W')) ∧
      ∃ p ∈ G, Short.Trace L A f U r p ∧
        ∀ {H}, ∀ z : Generic P H, p ∈ H → real (extension L z) (z.name r) := by
  let E := extension L g
  let e := checkInclusion L g
  obtain ⟨x,a,u,v⟩ := pointed (pairing_image e h₀) (Candidate.tags E) ((characterization top sigma _).mp m)
  obtain ⟨r,rfl⟩ := as_name g x
  have j (x) (hx : real E x) : E.atPair (g.name U) (g.name r) x ↔ E.mem x W' := by
    refine (l g _ _ a hx).trans ?_
    change Evaluates E E.omega _ _ _ (e.j (M.succ (M.succ M.empty))) _ _ _ ↔ _
    rw [e.succ,e.succ,e.zero]
    exact eval_iff u v
  exact ⟨r,a,j,cone L g (A := A) (U := U) (r := r) (f := f)
    ⟨a,fun _ _ d b t => (j _ (real_image e d)).trans (k _ _ d b t)⟩⟩

end IU13B1.TraceName
