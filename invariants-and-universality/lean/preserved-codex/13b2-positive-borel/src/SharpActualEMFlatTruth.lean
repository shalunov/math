import SharpActualEMPlainSelectors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A v W Q D F T γ i n s t a b c p d L : V.obj} {P : V.obj → Prop}

/-- A Boolean combination of atoms and quantifiers whose bodies are
internally quantifier-free. Both Boolean depths may be nonstandard. -/
def sharpEMFlat (G : SharpEMDecoder V) (c : V.obj) : Prop :=
  ∃ L, V.sub L G.C ∧ V.mem c L ∧ ∀ p, V.mem p L →
    (∀ q, V.atPair G.Fl p q ∨ V.atPair G.Fr p q → V.mem q L) ∧
    ∀ q, V.atPair G.Bdy p q → sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy q

theorem sharp_actual_em_flat_stock (G : SharpEMDecoder V) :
    ∃ U, ∀ c, V.mem c U ↔ sharpEMFlat G c := by
  obtain ⟨U,read⟩ := V.cut G.C (push G.C (push G.Fl (push G.Fr (V.env G.Bdy))))
    (fun u => ∃ L, V.sub L (u 1) ∧ V.mem (u 0) L ∧ ∀ p, V.mem p L →
      (∀ q, V.atPair (u 2) p q ∨ V.atPair (u 3) p q → V.mem q L) ∧
      ∀ q, V.atPair (u 4) p q → sharpEMNoQuantifier V (u 1) (u 2) (u 3) (u 4) q)
    (by unfold sharpEMNoQuantifier; int16410)
  change ∀ c, V.mem c U ↔ V.mem c G.C ∧ sharpEMFlat G c at read
  refine ⟨U,fun c => (read c).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨_,sub,cl,_⟩ := h
  exact sub _ cl

/-- Only selector domains at quantifiers reached through Boolean edges
are needed. The two least failures may be different objects. -/
theorem sharp_actual_em_boolean_truth (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A v W Q D F T)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (atoms : ∀ p, V.mem p G.C →
      (sharpAtomic V G.EL G.ER G.ML G.MR G.Mk A p a ↔
       sharpAtomic V G.EL G.ER G.ML G.MR G.Mk A p b))
    (lc : V.sub L G.C) (cl : V.mem c L)
    (down : ∀ p q, V.mem p L → V.atPair G.Fl p q ∨ V.atPair G.Fr p q → V.mem q L)
    (sel : ∀ p d, V.mem p L → V.mem d G.C → V.atPair G.Bdy p d →
      ((∃ x, sharpEMLeastFailure V W Q T d a x) ↔ ∃ y, sharpEMLeastFailure V W Q T d b y)) :
    V.atPair T c a ↔ V.atPair T c b := by
  obtain ⟨_,_,_,_,_,read⟩ := sharp_actual_em_slice_reader G f.2
  obtain ⟨Bad,bad⟩ := V.cut V.omega (push G.K (push L (push T (push a (V.env b)))))
    (fun s => ∃ p, V.atPair (s 1) p (s 0) ∧ V.mem p (s 2) ∧
      ¬ (V.atPair (s 3) p (s 4) ↔ V.atPair (s 3) p (s 5))) (by int16410)
  change ∀ r, V.mem r Bad ↔ V.mem r V.omega ∧ ∃ p, V.atPair G.K p r ∧ V.mem p L ∧
    ¬ (V.atPair T p a ↔ V.atPair T p b) at bad
  have rank {p : V.obj} (pl : V.mem p L) (diff : ¬ (V.atPair T p a ↔ V.atPair T p b)) :
      V.mem (V.app G.K p) Bad := by
    have k := G.rank.2 _ (lc _ pl)
    exact (bad _).mpr ⟨k.1,p,k.2,pl,diff⟩
  apply Classical.byContradiction
  intro diff
  obtain ⟨r,rb,least⟩ := V.laws.foundation Bad (nonempty_set (rank cl diff))
  obtain ⟨_,p,pr,pl,fail⟩ := (bad _).mp rb
  have pc := lc _ pl
  by_cases quant : ∃ d, V.mem d G.C ∧ V.atPair G.Bdy p d
  · obtain ⟨d,dc,pd⟩ := quant
    have eq := (sharp_actual_em_negative_domain G f pc dc pd am).symm.trans
      ((sel _ _ pl dc pd).trans (sharp_actual_em_negative_domain G f pc dc pd bm))
    apply fail
    exact ⟨fun yes => Classical.byContradiction fun no => eq.mpr no yes,
      fun yes => Classical.byContradiction fun no => eq.mp no yes⟩
  have near {q : V.obj} (edge : V.atPair G.Fl p q ∨ V.atPair G.Fr p q) :
      V.atPair T q a ↔ V.atPair T q b := by
    have ql := down p q pl edge
    have qr := G.decrease _ _ pc (lc _ ql) (edge.imp_right Or.inl)
    rw [map_at G.rank pr] at qr
    exact Classical.byContradiction fun ne => least _ qr (rank ql ne)
  apply fail
  rw [read.step _ _ pc am,read.step _ _ pc bm]
  unfold sharpEMClause
  refine or_congr (atoms _ pc) (or_congr ?_ ?_)
  · refine exists_congr fun u => exists_congr fun w => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun l => and_congr_right fun r => ?_
    exact imp_congr (near (.inl l)) (near (.inr r))
  · exact iff_of_false (fun h => quant h.1) (fun h => quant h.1)

/-- Truth at every internal rank-one Boolean code is invariant under
simultaneous changes along the two prescribed tuples. -/
theorem sharp_actual_em_flat_truth (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A v W Q D F T)
    (lv : ¬ ∃ z, V.mem z v ∧ v = V.succ z) (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ z, P z → V.Ordinal z ∧ V.mem γ z ∧ V.mem z v ∧
      ¬ ∃ q, V.mem q z ∧ z = V.succ q)
    (pi : P i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W P i n s) (lt : sharpEMFrameLater V W P i n t)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (mv : ∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app b h))
    (flat : sharpEMFlat G c) : V.atPair T c a ↔ V.atPair T c b := by
  obtain ⟨L,lc,cl,closed⟩ := flat
  have pts (z) (pz : P z) : V.Ordinal z ∧ V.mem γ z := ⟨(ord _ pz).1,(ord _ pz).2.1⟩
  refine sharp_actual_em_boolean_truth G f am bm
    (fun d _ => sharp_actual_em_frame_atoms og ag pts pi nw ls lt am bm mv _ _ _ _ _ d)
    lc cl (fun _ _ pl => (closed _ pl).1 _) ?_
  intro p d pl dc pd
  exact sharp_actual_em_plain_selectors G f lv og ag ord pi nw ls lt am bm mv dc
    ((closed _ pl).2 _ pd)

/-- The parent code alone certifies agreement of the selector domains. -/
theorem sharp_actual_em_flat_selectors (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A v W Q D F T)
    (lv : ¬ ∃ z, V.mem z v ∧ v = V.succ z) (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ z, P z → V.Ordinal z ∧ V.mem γ z ∧ V.mem z v ∧
      ¬ ∃ q, V.mem q z ∧ z = V.succ q)
    (pi : P i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W P i n s) (lt : sharpEMFrameLater V W P i n t)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (mv : ∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app b h))
    (flat : sharpEMFlat G p) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d) :
    ((∃ x, sharpEMLeastFailure V W Q T d a x) ↔ ∃ y, sharpEMLeastFailure V W Q T d b y) := by
  have eq := sharp_actual_em_flat_truth G f lv og ag ord pi nw ls lt am bm mv flat
  obtain ⟨_,lc,pl,_⟩ := flat
  have pc := lc _ pl
  exact (sharp_actual_em_negative_domain G f pc dc pd am).trans
    ((not_congr eq).trans (sharp_actual_em_negative_domain G f pc dc pd bm).symm)

theorem sharp_actual_em_flat_good (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A v W Q D F T)
    (lv : ¬ ∃ z, V.mem z v ∧ v = V.succ z) (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ z, P z → V.Ordinal z ∧ V.mem γ z ∧ V.mem z v ∧
      ¬ ∃ q, V.mem q z ∧ z = V.succ q) :
    ∃ U, (∀ c, V.mem c U ↔ sharpEMFlat G c) ∧ sharpEMFrameGood V A W U T P := by
  obtain ⟨U,read⟩ := sharp_actual_em_flat_stock G
  refine ⟨U,read,?_⟩
  intro i pi n nw s t ls lt a b am bm mv c cu
  exact sharp_actual_em_flat_truth G f lv og ag ord pi nw ls lt am bm mv ((read _).mp cu)

end IU13B2.Dyadic.InternalTree.Loom
