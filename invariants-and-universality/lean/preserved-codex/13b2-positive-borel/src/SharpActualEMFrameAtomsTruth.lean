import SharpActualEMFrameAtoms
import SharpActualEMSliceTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U γ a b c D : V.obj} {J : V.obj → Prop}

/-- At a code without an outgoing body edge the original truth equation
has just the atomic and implication alternatives. -/
private theorem emFrameNoBody (T : SharpTruthFrame V U A)
    (ae : V.mem a T.E) (cc : V.mem c T.C) (none : ∀ e, ¬ V.atPair T.Bdy c e) :
    V.atPair T.S c a ↔
      sharpAtomic V T.EL T.ER T.ML T.MR T.Mk A c a ∨
      ∃ d e, V.mem d T.C ∧ V.mem e T.C ∧ V.atPair T.Fl c d ∧ V.atPair T.Fr c e ∧
        (V.atPair T.S d a → V.atPair T.S e a) := by
  have node {p : V.obj} (pc : V.mem p T.C) : V.mem (V.ordered p a) T.D :=
    (T.nodes _).mpr ⟨p,a,pc,ae,rfl⟩
  have read {p : V.obj} (pd : V.mem (V.ordered p a) T.D) : V.mem p T.C := by
    obtain ⟨_,_,pc,_,e⟩ := (T.nodes _).mp pd
    exact (ordered_inj (M := V) e).1.symm ▸ pc
  have ca := node cc
  constructor
  · intro sat
    rcases ((T.truth _).mp sat).2 with h|⟨p,q,lp,rq,f⟩|⟨h,_⟩
    · obtain ⟨_,_,_,eq,atom⟩ := (T.atomic _).mp h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact .inl atom
    · have pd := (sharp_rel_bound T.left _ _ lp).2
      have qd := (sharp_rel_bound T.right _ _ rq).2
      obtain ⟨_,d,_,eq,rfl,fl⟩ := (T.left.2 _ _ ca pd).mp lp
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨_,e,_,eq',rfl,fr⟩ := (T.right.2 _ _ ca qd).mp rq
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq'
      exact .inr ⟨d,e,read pd,read qd,fl,fr,f⟩
    · obtain ⟨_,_,_,_,eq,edge⟩ := (T.quant _).mp h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact (none _ edge).elim
  · intro h
    refine (T.truth _).mpr ⟨ca,?_⟩
    rcases h with atom|⟨d,e,dc,ec,fl,fr,f⟩
    · exact .inl ((T.atomic _).mpr ⟨ca,c,a,rfl,atom⟩)
    · exact .inr (.inl ⟨_,_,(T.left.2 _ _ ca (node dc)).mpr ⟨c,d,a,rfl,rfl,fl⟩,
        (T.right.2 _ _ ca (node ec)).mpr ⟨c,e,a,rfl,rfl,fr⟩,f⟩)

/-- Internal Foundation is applied to the ranks of disagreeing nodes
at the first assignment. No standard bound on implication depth is used. -/
theorem sharp_actual_em_frame_no_quantifier (T : SharpTruthFrame V U A)
    (ae : V.mem a T.E) (be : V.mem b T.E)
    (atoms : ∀ d, V.mem d T.C →
      (sharpAtomic V T.EL T.ER T.ML T.MR T.Mk A d a ↔
       sharpAtomic V T.EL T.ER T.ML T.MR T.Mk A d b))
    (qf : sharpEMNoQuantifier V T.C T.Fl T.Fr T.Bdy c) :
    V.atPair T.S c a ↔ V.atPair T.S c b := by
  obtain ⟨D,sub,cd,close⟩ := qf
  obtain ⟨Bad,descr⟩ := V.cut V.omega (push D (push T.Rank (push a (push b (V.env T.S)))))
    (fun s => ∃ d p, V.mem d (s 1) ∧ p = V.ordered d (s 3) ∧ V.atPair (s 2) p (s 0) ∧
      ¬ (V.atPair (s 5) d (s 3) ↔ V.atPair (s 5) d (s 4))) (by int16410)
  change ∀ r, V.mem r Bad ↔ V.mem r V.omega ∧ ∃ d p, V.mem d D ∧ p = V.ordered d a ∧
    V.atPair T.Rank p r ∧ ¬ (V.atPair T.S d a ↔ V.atPair T.S d b) at descr
  have node {d : V.obj} (dd : V.mem d D) : V.mem (V.ordered d a) T.D :=
    (T.nodes _).mpr ⟨d,a,sub _ dd,ae,rfl⟩
  have bad {d : V.obj} (dd : V.mem d D) (no : ¬ (V.atPair T.S d a ↔ V.atPair T.S d b)) :
      V.mem (V.app T.Rank (V.ordered d a)) Bad :=
    (descr _).mpr ⟨(T.ranking.2 _ (node dd)).1,d,_,dd,rfl,(T.ranking.2 _ (node dd)).2,no⟩
  apply Classical.byContradiction
  intro first
  obtain ⟨r,rb,minimal⟩ := V.laws.foundation Bad (nonempty_set (bad cd first))
  obtain ⟨_,d,_,dd,rfl,rk,fail⟩ := (descr r).mp rb
  rw [← map_at T.ranking rk] at minimal
  obtain ⟨children,none⟩ := close _ dd
  have prior {e : V.obj} (edge : V.atPair T.Fl d e ∨ V.atPair T.Fr d e) :
      V.atPair T.S e a ↔ V.atPair T.S e b := by
    have ed := children _ edge
    have step : V.atPair T.L (V.ordered d a) (V.ordered e a) ∨
        V.atPair T.R (V.ordered d a) (V.ordered e a) ∨
        V.atPair T.H (V.ordered d a) (V.ordered e a) := by
      rcases edge with l|r
      · exact .inl ((T.left.2 _ _ (node dd) (node ed)).mpr ⟨d,e,a,rfl,rfl,l⟩)
      · exact .inr (.inl ((T.right.2 _ _ (node dd) (node ed)).mpr ⟨d,e,a,rfl,rfl,r⟩))
    exact Classical.byContradiction fun no =>
      minimal _ (T.children _ _ (node dd) step).2 (bad ed no)
  have dc := sub _ dd
  apply fail
  rw [emFrameNoBody T ae dc none,emFrameNoBody T be dc none]
  refine or_congr (atoms _ dc) (exists_congr fun e => exists_congr fun f =>
    and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun l => and_congr_right fun r => ?_)
  exact imp_congr (prior (.inl l)) (prior (.inr r))

/-- The original frame-good predicate on any internal stock of
quantifier-free codes, with the actual assignments and the same mark. -/
theorem sharp_actual_em_frame_good_no_quantifier
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ p, J p → V.Ordinal p ∧ V.mem γ p)
    (T : SharpTruthFrame V U A) (full : ∀ a, V.mem a T.E ↔ V.Map a V.omega U)
    (codes : ∀ c, V.mem c D → sharpEMNoQuantifier V T.C T.Fl T.Fr T.Bdy c) :
    sharpEMFrameGood V A U D T.S J := by
  intro i ji n nw z t zl tl a b ma mb varies c cd
  exact sharp_actual_em_frame_no_quantifier T ((full _).mpr ma) ((full _).mpr mb)
    (fun d _ => sharp_actual_em_frame_atoms og ag ord ji nw zl tl ma mb varies _ _ _ _ _ d)
    (codes c cd)

/-- Take exactly all internally quantifier-free codes by Separation. -/
theorem sharp_actual_em_frame_all_no_quantifier
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ p, J p → V.Ordinal p ∧ V.mem γ p)
    (T : SharpTruthFrame V U A) (full : ∀ a, V.mem a T.E ↔ V.Map a V.omega U) :
    ∃ D, (∀ c, V.mem c D ↔ sharpEMNoQuantifier V T.C T.Fl T.Fr T.Bdy c) ∧
      sharpEMFrameGood V A U D T.S J := by
  obtain ⟨D,r⟩ := V.cut T.C (push T.C (push T.Fl (push T.Fr (V.env T.Bdy))))
    (fun s => sharpEMNoQuantifier V (s 1) (s 2) (s 3) (s 4) (s 0))
    (by unfold sharpEMNoQuantifier; int16410)
  have codes (c : V.obj) : V.mem c D ↔ sharpEMNoQuantifier V T.C T.Fl T.Fr T.Bdy c := by
    rw [r]
    exact ⟨And.right,fun h => ⟨by obtain ⟨_,sub,cd,_⟩ := h; exact sub _ cd,h⟩⟩
  exact ⟨D,codes,sharp_actual_em_frame_good_no_quantifier og ag ord T full
    (fun c => (codes c).mp)⟩

private theorem emFrameRelation {C R S : V.obj} {p : V.obj → V.obj → Prop}
    (r : V.Rel C C R p) (s : V.Rel C C S p) : R = S := by
  apply V.laws.ext
  intro z
  constructor
  · intro h
    obtain ⟨x,y,xc,yc,rfl⟩ := r.1 _ h
    exact (s.2 _ _ xc yc).mpr ((r.2 _ _ xc yc).mp h)
  · intro h
    obtain ⟨x,y,xc,yc,rfl⟩ := s.1 _ h
    exact (r.2 _ _ xc yc).mpr ((s.2 _ _ xc yc).mp h)

/-- The same result for a literal ticket frame, using the child
relations of the supplied decoder and its own code stock. -/
theorem sharp_actual_em_ticket_good_no_quantifier {C E S : V.obj}
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ p, J p → V.Ordinal p ∧ V.mem γ p)
    (G : SharpEMDecoder V) (f : sharpEMTicketFrame V A U C E S) :
    C = G.C ∧ ∃ D, (∀ c, V.mem c D ↔ sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy c) ∧
      sharpEMFrameGood V A U D S J := by
  obtain ⟨eq,_⟩ := sharp_actual_em_slice_reader G f
  refine ⟨eq,?_⟩
  obtain ⟨T,_,syn,full,rfl,_,rfl⟩ := f
  obtain ⟨_,_,_,_,_,_,_,l,r,b⟩ := syn
  obtain ⟨_,_,_,_,_,_,_,l',r',b'⟩ := G.literal
  rw [eq] at l r b
  obtain ⟨D,read,good⟩ := sharp_actual_em_frame_all_no_quantifier og ag ord T full
  rw [eq,emFrameRelation l l',emFrameRelation r r',emFrameRelation b b'] at read
  exact ⟨D,read,good⟩

end IU13B2.Dyadic.InternalTree.Loom
