import SharpActualEMCrossHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A K W C D E F S T γ i a n : V.obj}

def sharpEMCrossSegment (V : ZFCModel.{0}) (A K C S T i : V.obj) :=
  ∀ a, V.Map a V.omega K →
    (∀ h, V.mem h V.omega → V.app a h = A ∨ V.mem (V.app a h) i) →
    ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair T c a)

private def emCrossFixedGraph (V : ZFCModel.{0}) (A b a n : V.obj) :=
  ∀ h x, V.mem h n → V.atPair a h x → x = A ∨ V.mem x b ∨ x = b

private theorem emCrossFixedRead {b : V.obj} (am : V.Map a V.omega K) (nw : V.sub n V.omega) :
    emCrossFixedGraph V A b a n ↔ sharpEMFixedPart V A b a n := by
  constructor
  · intro r h hn
    exact (r h _ hn (am.2 _ (nw _ hn)).2).imp_right (V.mem_succ _ _).mpr
  · intro r h x hn hx
    rw [← map_at am hx]
    exact (r h hn).imp_right (V.mem_succ _ _).mp

/-- Even for an internally nonstandard length, the ordinal parameters
in the prefix are bounded by one member of the nonempty segment. -/
theorem sharp_actual_em_cross_segment_bound (oi : V.Ordinal i) (gi : V.mem γ i)
    (am : V.Map a V.omega K)
    (row : ∀ h, V.mem h V.omega → V.app a h = A ∨ V.mem (V.app a h) i)
    (nw : V.mem n V.omega) : ∃ b, V.mem b i ∧ sharpEMFixedPart V A b a n := by
  obtain ⟨X,cut⟩ := V.cut V.omega (push A (push i (V.env a)))
    (fun s => ¬ ∃ b, V.mem b (s 2) ∧ emCrossFixedGraph V (s 1) b (s 3) (s 0))
    (by unfold emCrossFixedGraph; int16410)
  have read (m) : V.mem m X ↔ V.mem m V.omega ∧
      ¬ ∃ b, V.mem b i ∧ sharpEMFixedPart V A b a m := by
    refine (cut m).trans (and_congr_right fun mw => not_congr ?_)
    exact exists_congr fun b => and_congr Iff.rfl (emCrossFixedRead am (V.omega_ord.1 _ mw))
  apply Classical.byContradiction
  intro fail
  obtain ⟨m,mx,least⟩ := V.laws.foundation X (nonempty_set ((read _).mpr ⟨nw,fail⟩))
  obtain ⟨mw,bad⟩ := (read _).mp mx
  apply bad
  rcases V.pred _ mw with rfl|⟨u,uw,rfl⟩
  · exact ⟨γ,gi,fun _ h => (V.laws.empty_spec _ h).elim⟩
  have prev : ∃ b, V.mem b i ∧ sharpEMFixedPart V A b a u :=
    Classical.byContradiction fun no => least u ((V.mem_succ _ _).mpr (.inr rfl))
      ((read u).mpr ⟨uw,no⟩)
  obtain ⟨b,bi,old⟩ := prev
  have grow : ∃ d, V.mem d i ∧ V.sub (V.succ b) (V.succ d) ∧
      (V.app a u = A ∨ V.mem (V.app a u) (V.succ d)) := by
    rcases row u uw with mark|vi
    · exact ⟨b,bi,fun _ t => t,.inl mark⟩
    rcases oi.2.2 _ _ vi bi with eq|vb|bv
    · exact ⟨b,bi,fun _ t => t,.inr ((V.mem_succ _ _).mpr (.inr eq))⟩
    · exact ⟨b,bi,fun _ t => t,.inr ((V.mem_succ _ _).mpr (.inl vb))⟩
    refine ⟨_,vi,?_,.inr ((V.mem_succ _ _).mpr (.inr rfl))⟩
    intro z zs
    apply (V.mem_succ _ _).mpr
    exact .inl (((V.mem_succ _ _).mp zs).elim ((ord_mem oi vi).1 _ bv z)
      (fun zb => zb.symm ▸ bv))
  obtain ⟨d,di,inc,last⟩ := grow
  refine ⟨d,di,fun h hs => ?_⟩
  rcases (V.mem_succ _ _).mp hs with hu|rfl
  · exact (old h hu).imp_right (inc _)
  · exact last

/-- Every code can be tested at a successor segment by padding the
unused tail with the mark. This also handles a limit endpoint. -/
theorem sharp_actual_em_cross_segment_of_successors (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A K C E S) (g : sharpEMTicketFrame V A W D F T)
    (kw : V.sub K W) (ak : V.mem A K) (oi : V.Ordinal i) (gi : V.mem γ i)
    (old : ∀ b, V.mem b i → sharpEMCrossSegment V A K G.C S T (V.succ b)) :
    sharpEMCrossSegment V A K G.C S T i := by
  intro a am row c cc
  obtain ⟨n,nw,read⟩ := sharp_actual_em_internal_prefix_decoder G cc
  obtain ⟨b,bi,fixed⟩ := sharp_actual_em_cross_segment_bound oi gi am row nw
  obtain ⟨q,qm,same,all⟩ := sharp_actual_em_pad_fixed am ak nw fixed
  have low := old b bi q qm (fun h hw =>
    all _ (V.laws.infinity.1.2 h hw) _ ((V.mem_succ _ _).mpr (.inr rfl))) c cc
  exact ((read _ _ _ _ _ f).2 _ _ am qm same).trans (low.trans
    ((read _ _ _ _ _ g).2 _ _ (sharp_em_map_widen am kw) (sharp_em_map_widen qm kw) same).symm)

private theorem emCrossSegmentFailures (V : ZFCModel.{0}) (A K C S T i : V.obj) :
    ∃ X, ∀ b, V.mem b X ↔ V.mem b i ∧ ¬ sharpEMCrossSegment V A K C S T (V.succ b) := by
  obtain ⟨X,cut⟩ := V.cut i (push A (push K (push C (push S (push T (V.env V.omega))))))
    (fun s => ¬ ∀ a, V.Map a (s 6) (s 2) → emCrossFixedGraph V (s 1) (s 0) a (s 6) →
      ∀ c, V.mem c (s 3) → (V.atPair (s 4) c a ↔ V.atPair (s 5) c a))
    (by
      unfold emCrossFixedGraph
      repeat first | apply D.graph | apply D.atom | apply D.atPair | apply D.equal
                   | apply D.either | apply D.iff | apply D.neg | apply D.imp | apply D.every)
  refine ⟨X,fun b => (cut b).trans (and_congr Iff.rfl (not_congr ?_))⟩
  refine forall_congr' fun a => imp_congr_right fun am => ?_
  exact imp_congr (emCrossFixedRead am (fun _ h => h)) Iff.rfl

/-- Minimize the failing successor indices internally. All the smaller
successor tests imply agreement on the entire preceding segment. -/
theorem sharp_actual_em_cross_first (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A K C E S) (g : sharpEMTicketFrame V A W D F T)
    (kw : V.sub K W) (ak : V.mem A K) (oi : V.Ordinal i) (gi : V.mem γ i)
    (fixed : sharpEMCrossSegment V A K G.C S T (V.succ γ))
    (bad : ¬ sharpEMCrossSegment V A K G.C S T i) :
    ∃ b, V.mem b i ∧ V.mem γ b ∧ sharpEMCrossSegment V A K G.C S T b ∧
      ¬ sharpEMCrossSegment V A K G.C S T (V.succ b) := by
  obtain ⟨X,read⟩ := emCrossSegmentFailures V A K G.C S T i
  have ne : X ≠ V.empty := by
    intro eq
    apply bad
    apply sharp_actual_em_cross_segment_of_successors G f g kw ak oi gi
    exact fun b bi => Classical.byContradiction fun no =>
      V.laws.empty_spec _ (eq ▸ (read b).mpr ⟨bi,no⟩)
  obtain ⟨b,bx,least⟩ := V.laws.foundation X ne
  obtain ⟨bi,fail⟩ := (read b).mp bx
  have gb : V.mem γ b := by
    rcases oi.2.2 _ _ bi gi with eq|bg|gb
    · exact (fail (eq.symm ▸ fixed)).elim
    · apply False.elim
      apply fail
      intro a am row
      refine fixed a am (fun h hw => (row h hw).imp_right ?_)
      intro t
      apply (V.mem_succ _ _).mpr
      exact .inl (((V.mem_succ _ _).mp t).elim ((ord_mem oi gi).1 _ bg _)
        (fun eq => eq.symm ▸ bg))
    · exact gb
  refine ⟨b,bi,gb,?_,fail⟩
  apply sharp_actual_em_cross_segment_of_successors G f g kw ak (ord_mem oi bi) gb
  exact fun r rb => Classical.byContradiction fun no =>
    least r rb ((read r).mpr ⟨oi.1 _ bi _ rb,no⟩)

end IU13B2.Dyadic.InternalTree.Loom
