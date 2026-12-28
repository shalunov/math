import SharpMarkedNameReplacement
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B : V.obj}

def sharpFLabels : Formula :=
  .all (.all (.imp (sharpBAtPair 3 1 0).compile
    (sharpFAnd
      (.all (.imp (.mem 0 2) (sharpFEx (sharpFAnd (sharpBAtPair 5 1 0).compile
        (.all (.imp (.mem 0 5) (sharpBAtPair 3 1 0).compile))))))
      (.all (.all (.imp (sharpBAtPair 2 1 0).compile
        (sharpFEx (sharpFAnd (.mem 0 4) (sharpBAtPair 6 0 2).compile))))))))

theorem sharp_sat_label_entry (s : Nat → V.obj) (F a t : Nat)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    sharpSat V B s (sharpBAtPair F a t).compile ↔ V.atPair (s F) (s a) (s t) :=
  (sharp_sat_bounded _ _ sc).trans (sharp_bat_pair_sat _ _ _ _)

theorem sharp_marked_push_in {s : Nat → V.obj} {x : V.obj}
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) (xc : sharpLiteralConstructible V B x) :
    ∀ n, sharpLiteralConstructible V B (push x s n) := by
  intro n; cases n with | zero => exact xc | succ n => exact sc n

theorem sharp_sat_labels (s : Nat → V.obj) (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    sharpSat V B s sharpFLabels ↔ Labels V (s 0) (s 1) := by
  let one := fun x u => push u (push x s)
  have oc (x u : V.obj) (xc : sharpLiteralConstructible V B x) (uc : sharpLiteralConstructible V B u) :=
    sharp_marked_push_in (sharp_marked_push_in sc xc) uc
  have tr := sharp_literal_constructible_transitive V B
  have forward (x u : V.obj) (xc : sharpLiteralConstructible V B x) (uc : sharpLiteralConstructible V B u) :
      sharpSat V B (one x u)
        (.all (.imp (.mem 0 2) (sharpFEx (sharpFAnd (sharpBAtPair 5 1 0).compile
          (.all (.imp (.mem 0 5) (sharpBAtPair 3 1 0).compile)))))) ↔
        (∀ y, V.mem y x → ∃ v, V.atPair (s 1) y v ∧ ∀ p, V.mem p (s 0) → V.atPair u v p) := by
    change (∀ y, sharpLiteralConstructible V B y → V.mem y x →
      sharpSat V B (push y (one x u)) (sharpFEx (sharpFAnd _ _))) ↔ _
    simp only [sharp_sat_exist,sharp_sat_and]
    have tests (y v : V.obj) (yc : sharpLiteralConstructible V B y) (vc : sharpLiteralConstructible V B v) :
        sharpSat V B (push v (push y (one x u))) (sharpBAtPair 5 1 0).compile ↔ V.atPair (s 1) y v :=
      sharp_sat_label_entry _ _ _ _ (sharp_marked_push_in (sharp_marked_push_in (oc x u xc uc) yc) vc)
    have all (y v : V.obj) (yc : sharpLiteralConstructible V B y) (vc : sharpLiteralConstructible V B v) :
        sharpSat V B (push v (push y (one x u))) (.all (.imp (.mem 0 5) (sharpBAtPair 3 1 0).compile)) ↔
          ∀ p, V.mem p (s 0) → V.atPair u v p := by
      have cc := sharp_marked_push_in (sharp_marked_push_in (oc x u xc uc) yc) vc
      change (∀ p, sharpLiteralConstructible V B p → V.mem p (s 0) →
        sharpSat V B (push p (push v (push y (one x u)))) (sharpBAtPair 3 1 0).compile) ↔ _
      exact ⟨fun h p hp => (sharp_sat_label_entry _ _ _ _ (sharp_marked_push_in cc (tr _ _ (sc 0) hp))).mp
        (h p (tr _ _ (sc 0) hp) hp),
        fun h p cp hp => (sharp_sat_label_entry _ _ _ _ (sharp_marked_push_in cc cp)).mpr (h p hp)⟩
    constructor
    · intro h y yx
      have yc := tr _ _ xc yx
      obtain ⟨v,vc,j,k⟩ := h y yc yx
      exact ⟨v,(tests y v yc vc).mp j,(all y v yc vc).mp k⟩
    · intro h y yc yx
      obtain ⟨v,j,k⟩ := h y yx
      have vc := (sharp_marked_atPair_fields (sc 1) j).2
      exact ⟨v,vc,(tests y v yc vc).mpr j,(all y v yc vc).mpr k⟩
  have back (x u : V.obj) (xc : sharpLiteralConstructible V B x) (uc : sharpLiteralConstructible V B u) :
      sharpSat V B (one x u)
        (.all (.all (.imp (sharpBAtPair 2 1 0).compile
          (sharpFEx (sharpFAnd (.mem 0 4) (sharpBAtPair 6 0 2).compile))))) ↔
        ∀ v p, V.atPair u v p → ∃ y, V.mem y x ∧ V.atPair (s 1) y v := by
    change (∀ v, sharpLiteralConstructible V B v → ∀ p, sharpLiteralConstructible V B p →
      sharpSat V B (push p (push v (one x u))) (sharpBAtPair 2 1 0).compile →
      sharpSat V B (push p (push v (one x u))) (sharpFEx (sharpFAnd _ _))) ↔ _
    simp only [sharp_sat_exist,sharp_sat_and]
    constructor
    · intro h v p e
      obtain ⟨vc,pc⟩ := sharp_marked_atPair_fields uc e
      have c := sharp_marked_push_in (sharp_marked_push_in (oc x u xc uc) vc) pc
      obtain ⟨y,yc,yx,t⟩ := h v vc p pc ((sharp_sat_label_entry _ _ _ _ c).mpr e)
      exact ⟨y,yx,(sharp_sat_label_entry _ _ _ _ (sharp_marked_push_in c yc)).mp t⟩
    · intro h v vc p pc e
      have c := sharp_marked_push_in (sharp_marked_push_in (oc x u xc uc) vc) pc
      obtain ⟨y,yx,t⟩ := h v p ((sharp_sat_label_entry _ _ _ _ c).mp e)
      have yc := tr _ _ xc yx
      exact ⟨y,yc,yx,(sharp_sat_label_entry _ _ _ _ (sharp_marked_push_in c yc)).mpr t⟩
  unfold sharpFLabels Labels
  change (∀ x, sharpLiteralConstructible V B x → ∀ u, sharpLiteralConstructible V B u →
      sharpSat V B (one x u) (sharpBAtPair 3 1 0).compile →
      sharpSat V B (one x u) (sharpFAnd _ _)) ↔ _
  simp only [sharp_sat_and]
  constructor
  · intro h x u t
    obtain ⟨xc,uc⟩ := sharp_marked_atPair_fields (sc 1) t
    obtain ⟨f,j⟩ := h x xc u uc ((sharp_sat_label_entry _ _ _ _ (oc x u xc uc)).mpr t)
    exact ⟨(forward x u xc uc).mp f,(back x u xc uc).mp j⟩
  · intro h x xc u uc t
    obtain ⟨f,j⟩ := h x u ((sharp_sat_label_entry _ _ _ _ (oc x u xc uc)).mp t)
    exact ⟨(forward x u xc uc).mpr f,(back x u xc uc).mpr j⟩

end IU13B2.Dyadic.InternalTree.Loom
