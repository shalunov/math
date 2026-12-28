import SharpMarkedForces
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

def sharpMarkedDecisionCuts (M : Presentation O) (B : V.obj) : Prop :=
  ∀ (s : Nat → V.obj), (∀ n, sharpLiteralConstructible V B (s n)) → ∀ f : Formula,
    (∃ D, sharpLiteralConstructible V B D ∧ ∀ p, V.mem p D ↔
      V.mem p M.carrier ∧ DecidesAt O (sharpMarkedForces O B s f) p) ∧
    (∃ D, sharpLiteralConstructible V B D ∧ ∀ p, V.mem p D ↔
      V.mem p M.carrier ∧ DecidesAt O (sharpMarkedBad O B s f) p)

theorem sharp_marked_ordinary_truth (M : Presentation O) (g : Generic O S)
    {B : V.obj} (pc : sharpLiteralConstructible V B M.carrier)
    (lc : sharpLiteralConstructible V B M.edges) (cuts : sharpMarkedDecisionCuts M B)
    (f : Formula) (s : Nat → V.obj) (src : ∀ n, sharpLiteralConstructible V B (s n)) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (g.name ∘ s) f ↔
      Seen S (sharpMarkedForces O B s f) := by
  have dec (s : Nat → V.obj) (sc : ∀ n, sharpLiteralConstructible V B (s n)) (f : Formula) :
      ∃ p, S p ∧ DecidesAt O (sharpMarkedForces O B s f) p := by
    obtain ⟨D,dc,d⟩ := (cuts s sc f).1
    exact sharp_marked_force_decision_from_cut M g pc lc dc d
  have bad (s : Nat → V.obj) (sc : ∀ n, sharpLiteralConstructible V B (s n)) (f : Formula) :
      ∃ p, S p ∧ DecidesAt O (sharpMarkedBad O B s f) p := by
    obtain ⟨D,dc,d⟩ := (cuts s sc f).2
    exact sharp_marked_force_decision_from_cut M g pc lc dc d
  induction f generalizing s with
  | eq i j => exact g.truth s (.eq i j)
  | mem i j => exact g.truth s (.mem i j)
  | bot => exact ⟨False.elim,fun ⟨_,_,f⟩ => f⟩
  | imp a b ia ib =>
    change (sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (g.name ∘ s) a →
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (g.name ∘ s) b) ↔ _
    refine (imp_congr (ia s src) (ib s src)).trans ?_
    constructor
    · intro imp
      obtain ⟨p,pg,ap⟩ := dec s src a
      rcases ap with yes|no
      · obtain ⟨q,qg,qb⟩ := imp ⟨p,pg,yes⟩
        exact ⟨q,qg,fun r rq _ => ⟨r,⟨rq.1,rq.1,O.refl r rq.1⟩,sharpMarkedForces_mono qb rq⟩⟩
      · exact ⟨p,pg,fun r rp h => (no r rp h).elim⟩
    · rintro ⟨p,pg,pf⟩ ⟨q,qg,qa⟩
      obtain ⟨r,rg,rp,rq⟩ := g.directed p pg q qg
      exact sharp_marked_force_meet_below g rg (dec s src b)
        (fun u ur => pf u (sharp_refines_trans ur rp) (sharpMarkedForces_mono qa (sharp_refines_trans ur rq)))
  | all a ih =>
    have src' (x : V.obj) (xc : sharpLiteralConstructible V B x) (i : Nat) :
        sharpLiteralConstructible V B (push x s i) := by cases i with | zero => exact xc | succ i => exact src i
    have eq (x : V.obj) : g.name ∘ push x s = push (g.name x) (g.name ∘ s) := by
      funext i; cases i <;> rfl
    change (∀ y, sharpMarkedGenericImage M g B y →
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (push y (g.name ∘ s)) a) ↔ _
    have claim :
        (∀ y, sharpMarkedGenericImage M g B y →
          sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (push y (g.name ∘ s)) a) ↔
          ∀ x, sharpLiteralConstructible V B x → Seen S (sharpMarkedForces O B (push x s) a) := by
      constructor
      · intro h x xc
        exact (ih _ (src' x xc)).mp (by exact (eq x).symm ▸ h _ ⟨x,xc,rfl⟩)
      · rintro h y ⟨x,xc,rfl⟩
        refine (eq x) ▸ ?_
        exact (ih _ (src' x xc)).mpr (h _ xc)
    rw [claim]
    constructor
    · intro h
      obtain ⟨p,pg,hh⟩ := bad s src a
      rcases hh with ⟨x,xc,no⟩|good
      · obtain ⟨q,qg,qa⟩ := h x xc
        obtain ⟨r,_,rp,rq⟩ := g.directed p pg q qg
        exact (no r rp (sharpMarkedForces_mono qa rq)).elim
      · refine ⟨p,pg,fun x xc q qp => ?_⟩
        apply Classical.byContradiction
        intro no
        exact good q qp ⟨x,xc,fun r rq h => no ⟨r,rq,h⟩⟩
    · rintro ⟨p,pg,pf⟩ x xc
      exact sharp_marked_force_meet_below g pg (dec _ (src' x xc) a) (pf x xc)

end IU13B2.Dyadic.InternalTree.Loom
