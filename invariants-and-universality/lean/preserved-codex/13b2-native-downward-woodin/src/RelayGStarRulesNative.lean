import RelayGStarWordNative

set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

/-- Finite-word predecessor required by the *referenced* earlier round
in rule 6. A restriction to some unrelated earlier round is not enough. -/
def GStarPred (V : ZFCModel.{0}) (len oldLen t old : V.obj) : Prop :=
  V.mem oldLen V.omega ∧ len = V.succ oldLen ∧ V.Map old oldLen V.omega ∧
    ∀ i, V.mem i oldLen → V.app old i = V.app t i

theorem gstar_pred_exists_unique {j t : V.obj} (hj : V.mem j V.omega)
    (ht : V.Map t (V.succ j) V.omega) (hs : V.sub j (V.succ j)) :
    ∃ old, GStarPred V (V.succ j) j t old ∧
      ∀ b, GStarPred V (V.succ j) j t b → b = old := by
  obtain ⟨p,m,e⟩ := restrict_model_word ht hs
  refine ⟨p,⟨hj,rfl,m,e⟩,?_⟩
  intro b hb
  exact model_word_eq_of_eval hb.2.2.1 m
    (fun i hi => (hb.2.2.2 i hi).trans (e i hi).symm)

/-- Neeman §5.13 rule 6. The supplied tables are indexed by the model's
actual internal round ordinal; only the type-extension predicate remains
an atom here. -/
def GStarNonroot (V : ZFCModel.{0}) (n l k t u oldLen oldWord oldSubtype exceeds : V.obj) : Prop :=
  V.mem l n ∧ ∃ j s w,
    V.atPair oldLen l j ∧ V.atPair oldWord l s ∧ V.atPair oldSubtype l w ∧
    GStarPred V k j t s ∧ V.atPair exceeds u w

theorem gstar_nonroot_reference {n l k t u lens words subtypes exceeds : V.obj}
    {j s w Words : V.obj}
    (ml : V.Map lens n V.omega) (mt : V.Map words n Words)
    (h : GStarNonroot V n l k t u lens words subtypes exceeds)
    (ej : j = V.app lens l) (es : s = V.app words l) (ew : w = V.app subtypes l)
    {W : V.obj} (mw : V.Map subtypes n W) :
    V.mem l n ∧ GStarPred V k j t s ∧ V.atPair exceeds u w := by
  obtain ⟨hl,j',s',w',hj,hs,hw,p,e⟩ := h
  rw [ej,es,ew,map_at ml hj,map_at mt hs,map_at mw hw]
  exact ⟨hl,p,e⟩

end IU13B2.Dyadic.InternalTree.Loom
