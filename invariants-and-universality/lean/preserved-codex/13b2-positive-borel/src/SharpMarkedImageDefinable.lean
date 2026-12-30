import SharpMarkedIndiscernibleTransfer
import RiseInterpretLift
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross IU13B2.Dyadic.Fragment
open IU13B2.Dyadic.InternalTree.Rise
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

def sharpEvalRule (V : ZFCModel.{0}) (T F g : V.obj) : Prop :=
  ∀ x u, V.mem x T → V.atPair g x u → ∀ v,
    V.mem v u ↔ ∃ y p, V.mem p F ∧ V.atPair x y p ∧ V.atPair g y v

theorem sharp_eval_rule_def (V : ZFCModel.{0}) (T F g : Nat) :
    V.D (fun s => sharpEvalRule V (s T) (s F) (s g)) := by
  unfold sharpEvalRule
  apply D.every
  apply D.every
  refine (D.atom V 1 (T+2)).imp ((D.atPair V (g+2) 1 0).imp ?_)
  apply D.every
  exact (D.atom V 0 1).iff
    (D.some (D.some ((D.atom V 0 (F+5)).both
      ((D.atPair V 4 1 0).both (D.atPair V (g+5) 1 2)))))

theorem sharp_eval_table_def (V : ZFCModel.{0}) (T F R g : Nat) :
    V.D (fun s => Read.Evaluation V (s T) (s F) (s R) (s g)) := by
  have tf : V.D (fun s => V.isTrans (s T)) :=
    D.every ((D.atom V 0 (T+1)).imp (D.every ((D.atom V 0 1).imp (D.atom V 0 (T+2)))))
  refine D.congr (tf.both ((D.graph V g T R).both (sharp_eval_rule_def V T F g))) ?_
  intro s
  constructor
  · rintro ⟨tr,map,rule⟩
    refine ⟨tr,map,fun x xx v => ?_⟩
    refine (rule x _ xx (map.2 _ xx).2 v).trans ?_
    constructor
    · rintro ⟨y,p,fp,e,yv⟩
      have live : Read.Live V (s F) x y := ⟨p,fp,e⟩
      exact ⟨y,live,map_at map yv⟩
    · rintro ⟨y,⟨p,fp,e⟩,h⟩
      have yT := Read.stays tr xx ⟨p,fp,e⟩
      exact ⟨y,p,fp,e,h ▸ (map.2 _ yT).2⟩
  · intro h
    refine ⟨h.trans,h.map,fun x u xx e v => ?_⟩
    have eq := map_at h.map e
    rw [← eq,h.rule x xx v]
    constructor
    · rintro ⟨y,⟨p,fp,j⟩,r⟩
      have yt := Read.stays h.trans xx ⟨p,fp,j⟩
      exact ⟨y,p,fp,j,r ▸ (h.map.2 _ yt).2⟩
    · rintro ⟨y,p,fp,j,r⟩
      exact ⟨y,⟨p,fp,j⟩,map_at h.map r⟩

theorem sharp_eval_value_def (V : ZFCModel.{0}) (F x y : Nat) :
    V.D (fun s => interpret V (s F) (s x) = s y) := by
  let R (s : Nat → V.obj) := ∃ T U g,
    Read.Evaluation V T (s F) U g ∧ V.mem (s x) T ∧ V.atPair g (s x) (s y)
  have d : V.D R := by
    unfold R
    exact D.some (D.some (D.some ((sharp_eval_table_def V 2 (F+3) 1 0).both
      ((D.atom V (x+3) 2).both (D.atPair V 0 (x+3) (y+3))))))
  refine D.congr d fun s => ?_
  constructor
  · rintro ⟨T,U,g,h,i,e⟩
    exact ((interprets V (s F) (s x)).choose_spec _ _ _ h i).symm.trans (map_at h.map e)
  · intro h
    obtain ⟨T,tr,i⟩ := ground_transitive_cover V (s x)
    obtain ⟨U,g,h'⟩ := Read.evaluate tr (s F)
    refine ⟨T,U,g,h',i,?_⟩
    have eq := ((interprets V (s F) (s x)).choose_spec _ _ _ h' i).trans h
    exact eq ▸ (h'.map.2 _ i).2

theorem sharp_marked_name_image_definable (M : Presentation O) (g : Generic O S) (B : V.obj) :
    ∃ p F, ∃ φ : Formula, ∀ x : (extension M g).obj,
      φ.holds (extension M g).mem (push x (push p ((extension M g).env F))) ↔
        sharpMarkedGenericImage M g B x := by
  let E := extension M g
  let F := filterObj M g
  obtain ⟨p,δ,hδ⟩ := sharp_constructible_class_formula E (check M g B)
  let R (s : Nat → E.obj) := ∃ u,
    δ.holds E.mem (push u (fun _ => s 1)) ∧ interpret E (s 2) u = s 0
  have d : E.D R := by
    unfold R
    apply D.some
    have dδ : E.D (fun s => δ.holds E.mem (push (s 0) (fun _ => s 2))) := by
      refine ⟨sharpRename (push 0 (fun _ => 2)) δ,fun s => ?_⟩
      have eq : s ∘ push 0 (fun _ => 2) = push (s 0) (fun _ => s 2) := by
        funext n; cases n <;> rfl
      exact (sharp_rename _ _ _ _).trans (eq ▸ Iff.rfl)
    exact dδ.both (sharp_eval_value_def E 3 0 1)
  obtain ⟨f,hf⟩ := d
  refine ⟨p,F,f,fun x => (hf (push x (push p (E.env F)))).trans ?_⟩
  change (∃ u, δ.holds E.mem (push u (E.env p)) ∧ interpret E F u = x) ↔ _
  constructor
  · rintro ⟨u,hu,ux⟩
    obtain ⟨t,tc,rfl⟩ := (sharp_ground_constructible_class M g B u).mp ((hδ u).mp hu)
    exact ⟨t,tc,(interpret_name M g t).symm.trans ux⟩
  · rintro ⟨t,tc,rfl⟩
    exact ⟨check M g t,(hδ _).mpr ((sharp_ground_constructible_class M g B _).mpr ⟨t,tc,rfl⟩),
      interpret_name M g t⟩

end IU13B2.Dyadic.InternalTree.Loom
