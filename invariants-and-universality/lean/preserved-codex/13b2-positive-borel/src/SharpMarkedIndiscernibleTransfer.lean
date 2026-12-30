import SharpMarkedNameZF
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

def sharpCheckedForceSlots : Nat → Nat
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | 4 => 0 | n+5 => n+7

def sharpFCheckedForce (f : Formula) : Formula :=
  sharpFEx (sharpFEx (sharpFAnd (sharpRename (push 3 (fun _ => 1)) sharpFLabels)
    (sharpFAnd (sharpBAtPair 1 5 0).compile (sharpRename sharpCheckedForceSlots (sharpForceSyntax f)))))

theorem sharp_sat_checked_force (M : Presentation O) (pc : sharpLiteralConstructible V B M.carrier)
    (lc : sharpLiteralConstructible V B M.edges) {p x N : V.obj} (pv : O.valid p)
    (xc : sharpLiteralConstructible V B x) (nc : sharpLiteralConstructible V B N)
    (s : Nat → V.obj) (sc : ∀ n, sharpLiteralConstructible V B (s n)) (f : Formula) :
    sharpSat V B (sharpForceFrame M p (push x (push N s))) (sharpFCheckedForce f) ↔
      ∃ T, sharpLiteralConstructible V B T ∧ ∃ u, sharpLiteralConstructible V B u ∧
        Labels V M.carrier T ∧ V.atPair T x u ∧ sharpMarkedForces O B (push N (push u s)) f p := by
  unfold sharpFCheckedForce
  simp only [sharp_sat_exist]
  let w := sharpForceFrame M p (push x (push N s))
  have wc := sharpMarkedFrame_in M pc lc pv (sharp_marked_push_in (sharp_marked_push_in sc nc) xc)
  refine exists_congr fun T => and_congr_right fun tc => exists_congr fun u =>
    and_congr_right fun uc => ?_
  let v := push u (push T w)
  have vc := sharp_marked_push_in (sharp_marked_push_in wc tc) uc
  have e : v ∘ sharpCheckedForceSlots = sharpForceFrame M p (push N (push u s)) := by
    funext i; rcases i with _|_|_|_|_|i <;> rfl
  simp only [sharp_sat_and]
  exact and_congr ((sharp_class_rename _ _ _ _ _).trans (sharp_sat_labels _ (fun i => vc _)))
    (and_congr (sharp_sat_label_entry v 1 5 0 vc)
      ((sharp_class_rename _ _ _ _ _).trans (e.symm ▸ sharp_sat_force_compile M pc lc f _
        (sharp_marked_push_in (sharp_marked_push_in sc uc) nc) p pv)))

theorem sharp_original_filter_and_checked_type (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    {x y N : V.obj} (xc : sharpLiteralConstructible V B x) (yc : sharpLiteralConstructible V B y)
    (nc : sharpLiteralConstructible V B N) (label : genericLabel V M.carrier N)
    (s : Nat → V.obj) (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (same : ∀ p, V.mem p M.carrier → ∀ f : Formula,
      sharpSat V B (sharpForceFrame M p (push x (push N s))) f ↔
      sharpSat V B (sharpForceFrame M p (push y (push N s))) f) (f : Formula) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
      (push (filterObj M g) (push (check M g x) (g.name ∘ s))) f ↔
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
      (push (filterObj M g) (push (check M g y) (g.name ∘ s))) f := by
  let E := extension M g
  let Image := sharpMarkedGenericImage M g B
  have hit (k : V.obj) (kc : sharpLiteralConstructible V B k) :
      sharpClassSat E.mem Image (push (filterObj M g) (push (check M g k) (g.name ∘ s))) f ↔
        ∃ p, S p ∧ sharpSat V B (sharpForceFrame M p (push k (push N s))) (sharpFCheckedForce f) := by
    have eq (T u : V.obj) (h : Labels V M.carrier T) (j : V.atPair T k u) :
        (g.name ∘ push N (push u s) : Nat → E.obj) =
          push (filterObj M g) (push (check M g k) (g.name ∘ s)) := by
      funext i
      rcases i with _|_|i
      · exact label_interpretation M label g
      · exact (check_eq M g ⟨T,h,j⟩).symm
      · rfl
    constructor
    · intro h
      obtain ⟨T,u,tc,tl,row⟩ := sharp_marked_original_table_total pc kc
      have uc := (sharp_marked_atPair_fields tc row).2
      obtain ⟨p,pg,pf⟩ := (sharp_marked_actual_ordinary_truth M g pc lc f _
        (sharp_marked_push_in (sharp_marked_push_in sc uc) nc)).mp ((eq T u tl row).symm ▸ h)
      exact ⟨p,pg,(sharp_sat_checked_force M pc lc (g.valid p pg) kc nc s sc f).mpr
        ⟨T,tc,u,uc,tl,row,pf⟩⟩
    · rintro ⟨p,pg,h⟩
      obtain ⟨T,_,u,uc,tl,row,pf⟩ := (sharp_sat_checked_force M pc lc (g.valid p pg) kc nc s sc f).mp h
      exact eq T u tl row ▸ (sharp_marked_actual_ordinary_truth M g pc lc f _
        (sharp_marked_push_in (sharp_marked_push_in sc uc) nc)).mpr ⟨p,pg,pf⟩
  exact (hit x xc).trans ((exists_congr fun p => and_congr_right fun pg =>
    same p ((M.valid p).mpr (g.valid p pg)) (sharpFCheckedForce f)).trans (hit y yc).symm)

end IU13B2.Dyadic.InternalTree.Loom
