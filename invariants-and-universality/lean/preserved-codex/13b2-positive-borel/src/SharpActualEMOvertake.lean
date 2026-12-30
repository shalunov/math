import SharpActualEMVerticalGap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}
variable {k v Y d n R O C E S Z B F T a : V.obj}
variable {p y m W Q D E' T' : V.obj}


/-- Any realization reaching an adherent cap strictly above i
suffices for positive bodies on *arbitrary* internal assignments.
Equivalently an escaping positive selector forces every realizing
cap strictly below every such adherent cap. -/
theorem SharpEMRealizationTest.escape_below (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (g : sharpEMCutFrame V A v W Q D F T)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (am : V.Map a V.omega K) (pos : sharpEMUniversal G d)
    (fail : sharpEMLeastFailure V W Q T d a y) (out : ¬ V.mem y K)
    (low : sharpEMRealizingLevel V A γ σ σ L L i u U)
    (ht : sharpEMAdherent V H t) (it : V.mem i t) : V.mem u t := by
  obtain ⟨_,_,_,_,l⟩ := low.cut
  have ot := ht.elim (fun h => (q.tail.ord _ h).1) And.left
  obtain ⟨R,_,_,_,_,r⟩ := sharp_actual_em_cut_at A ot
  have iv := (q.ord iy).2.2.1
  have kw := sharp_actual_em_cut_sub f g iv
  have kr := sharp_actual_em_cut_sub f r it
  have rk := (sharp_actual_em_adherent_graph G q.facts.bound q.facts.mark q.tail
    (.inl q.hv) ht g r kw kr pc dc pd am y).mp fail
  have yes : V.atPair S p a := by
    apply (sharp_actual_em_quantifier_clause G f.2 pc dc pd am).mpr
    intro x xk
    exact sharp_actual_em_universal_inst G f g iv pos am xk
      (sharp_actual_em_all_inside f g iv fail out x xk)
  have live := (q.local_truth G low f l p a
    ((sharp_actual_em_internal_frame_codes G f.2).symm ▸ pc)
    ((sharp_actual_em_cut_stock f _).mpr am)).mp yes
  have no := (sharp_actual_em_negative_domain G r pc dc pd (sharp_em_map_widen am kr)).mp
    ⟨y,rk⟩
  rcases sharp_actual_em_receiver_compare l.1.1 ot with e|ut|tu
  · subst u
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_actual_em_cut_unique l r
    exact (no live).elim
  · exact ut
  · exact (no (sharp_actual_em_universal G r l tu (pos.all pc pd)
      (sharp_em_map_widen am kr) live)).elim

/-- No common realization with a point that passes the comparison
to v is possible for a failing point below it. Here the realizing
levels need not be ordered with respect to v. -/
theorem SharpEMRealizationTest.shared_return (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y) (jy : V.mem j Y)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A v W Q D F T)
    (r : sharpEMCutFrame V A j R Z B E' T')
    (left : sharpEMRealizingLevel V A γ σ σ L L i u U)
    (right : sharpEMRealizingLevel V A γ σ σ L L j u U)
    (ij : V.mem i j) (cl : sharpEMNegativeClosed G R W Q T) :
    sharpEMNegativeClosed G K W Q T := by
  obtain ⟨_,_,_,_,l⟩ := left.cut
  apply (sharp_actual_em_negative_closed_iff G f g (q.ord iy).2.2.1).mpr
  intro c b cc be
  have cb : V.mem c B := by
    rw [sharp_actual_em_internal_frame_codes G r.2]
    exact (sharp_actual_em_internal_frame_codes G f.2) ▸ cc
  have br := (sharp_actual_em_cut_stock r _).mpr
    (sharp_em_map_widen ((sharp_actual_em_cut_stock f _).mp be) (sharp_actual_em_cut_sub f r ij))
  exact (q.local_truth G left f l c b cc be).trans
    ((q.local_truth G right r l c b cb br).symm.trans
      ((sharp_actual_em_negative_closed_iff G r g (q.ord jy).2.2.1).mp cl _ _ cb br))

end IU13B2.Dyadic.InternalTree.Loom
