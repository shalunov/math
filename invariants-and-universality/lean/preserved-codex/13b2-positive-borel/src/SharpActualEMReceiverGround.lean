import SharpActualEMReceiverTable
import SharpActualEMBoundedHistory
import B2AllMarks

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ : V.obj} {J : V.obj → Prop}

/-- The internal intersection of two ordinals is one of the two. -/
theorem sharp_actual_em_receiver_compare {a b : V.obj} (oa : V.Ordinal a) (ob : V.Ordinal b) :
    a = b ∨ V.mem a b ∨ V.mem b a := by
  obtain ⟨c,read⟩ := V.cut a (V.env b) (fun s => V.mem (s 0) (s 1)) (by int16410)
  change ∀ i, V.mem i c ↔ V.mem i a ∧ V.mem i b at read
  have ca : V.sub c a := fun i h => ((read i).mp h).1
  have cb : V.sub c b := fun i h => ((read i).mp h).2
  have tr : V.isTrans c := fun i hi j hj => (read _).mpr
    ⟨oa.1 _ (ca i hi) _ hj,ob.1 _ (cb i hi) _ hj⟩
  rcases sharp_em_transitive_subordinal tr oa ca with eq|lt
  · exact (sharp_em_transitive_subordinal tr ob cb).elim
      (fun e => .inl (eq.symm.trans e)) (fun h => .inr (.inl (eq ▸ h)))
  · rcases sharp_em_transitive_subordinal tr ob cb with eq|lt'
    · exact .inr (.inr (eq ▸ lt))
    · exact (IU16410.not_self V c ((read c).mpr ⟨lt,lt'⟩)).elim

/-- Restrict exactly at the supplied ordinal bound. The literal marked
level at i contains the mark as soon as γ belongs to i. -/
theorem sharp_actual_em_receiver_above (h : groundGood V B J)
    (og : V.Ordinal γ) (bg : V.sub B γ) :
    forcingTail V (sharpLiteralConstructible V B) (fun i => J i ∧ V.mem γ i)
      (fun z => z = B) γ := by
  constructor
  · exact fun i ji => ⟨h.ord _ ji.1,ji.2⟩
  · intro d k od ok
    have bound : ∃ z, V.Ordinal z ∧ ∀ i, V.Ordinal i → V.mem z i → V.mem γ i ∧ V.mem k i := by
      rcases sharp_actual_em_receiver_compare og ok with eq|lt|gt
      · subst k
        exact ⟨γ,og,fun _ _ v => ⟨v,v⟩⟩
      · exact ⟨k,ok,fun _ o v => ⟨o.1 _ v _ lt,v⟩⟩
      · exact ⟨γ,og,fun _ o v => ⟨v,o.1 _ v _ gt⟩⟩
    obtain ⟨z,oz,above⟩ := bound
    obtain ⟨f,X,m,grow,inc⟩ := h.blocks d z od oz
    refine ⟨f,X,m,fun i id => ?_,inc⟩
    obtain ⟨j,l⟩ := grow i id
    obtain ⟨a,b⟩ := above _ (h.ord _ j) l
    exact ⟨⟨j,a⟩,b⟩
  · intro i ji n s t l r
    exact h.good _ ji.1 n s t ⟨fun a => ⟨(l.1 a).1.1,(l.1 a).2⟩,l.2⟩
      ⟨fun a => ⟨(r.1 a).1.1,(r.1 a).2⟩,r.2⟩
  · rintro i ⟨j,gi⟩
    have oi := h.ord _ j
    obtain ⟨U,lev,elem⟩ := h.cuts i j (h.limits _ j) (fun x xb => oi.1 _ gi _ (bg x xb))
    obtain ⟨tr,bu,_,seg⟩ := sharp_actual_em_history_mark bg oi gi lev
    exact ⟨U,⟨tr,fun _ e => e.symm ▸ bu,seg,elem⟩,elem.table⟩

theorem sharp_actual_em_receiver_ground (h : hasMarkedTails V) : allLiteralTails V := by
  intro A γ og ag
  obtain ⟨J,good⟩ := h A γ og ag
  exact ⟨_,sharp_actual_em_receiver_above good og ag⟩

end IU13B2.Dyadic.InternalTree.Loom
