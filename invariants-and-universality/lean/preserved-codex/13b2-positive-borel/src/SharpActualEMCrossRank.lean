import SharpActualEMCrossRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B K W C E S D F T c a : V.obj}

/-- Localize inside the initial segment ending at the least bad rank.
The segment is closed under each of the three syntax edges, so the
quantifier supplied by slice localization has that very rank. -/
theorem sharp_actual_em_cross_rank (G : SharpEMDecoder V)
    (small : sharpEMTicketFrame V B K C E S) (big : sharpEMTicketFrame V B W D F T)
    (sub : V.sub K W) (cc : V.mem c C) (ae : V.mem a E)
    (diff : ¬ (V.atPair S c a ↔ V.atPair T c a)) :
    ∃ p a d, V.mem p G.C ∧ V.mem a E ∧ V.atPair S p a ∧ ¬ V.atPair T p a ∧
      V.mem d G.C ∧ V.atPair G.Bdy p d ∧
      (∀ c b, V.mem c G.C → V.mem b E → V.mem (V.app G.K c) (V.app G.K p) →
        (V.atPair S c b ↔ V.atPair T c b)) ∧
      (∀ x, V.mem x K → sharpEMInst V W T d a x) := by
  have hc := (sharp_actual_em_slice_reader G small).1
  subst C
  let env := push G.K (push G.C (push E (push S (V.env T))))
  obtain ⟨Bad,bad⟩ := V.cut V.omega env (fun s => ∃ p g, V.atPair (s 1) p (s 0) ∧
    V.mem p (s 2) ∧ V.mem g (s 3) ∧ ¬ (V.atPair (s 4) p g ↔ V.atPair (s 5) p g))
    (by int16410)
  change ∀ i, V.mem i Bad ↔ V.mem i V.omega ∧ ∃ p g, V.atPair G.K p i ∧
    V.mem p G.C ∧ V.mem g E ∧ ¬ (V.atPair S p g ↔ V.atPair T p g) at bad
  have rank := G.rank.2 _ cc
  have start := (bad _).mpr ⟨rank.1,c,a,rank.2,cc,ae,diff⟩
  obtain ⟨i,ib,least⟩ := V.laws.foundation Bad (nonempty_set start)
  obtain ⟨iw,r,g,ri,rc,ge,fail⟩ := (bad _).mp ib
  have before (q b) (qc : V.mem q G.C) (be : V.mem b E) (qi : V.mem (V.app G.K q) i) :
      V.atPair S q b ↔ V.atPair T q b := by
    have k := G.rank.2 q qc
    exact Classical.byContradiction fun no =>
      least _ qi ((bad _).mpr ⟨k.1,q,b,k.2,qc,be,no⟩)
  obtain ⟨L,read⟩ := V.cut G.C (push G.K (V.env (V.succ i)))
    (fun s => ∃ k, V.atPair (s 1) (s 0) k ∧ V.mem k (s 2)) (by int16410)
  change ∀ z, V.mem z L ↔ V.mem z G.C ∧ ∃ k, V.atPair G.K z k ∧ V.mem k (V.succ i) at read
  have lc : V.sub L G.C := fun z zl => ((read z).mp zl).1
  have bound (z) (zl : V.mem z L) : V.mem (V.app G.K z) (V.succ i) := by
    obtain ⟨_,k,zk,ki⟩ := (read _).mp zl
    exact (map_at G.rank zk).symm ▸ ki
  have down (p d) (pl : V.mem p L) (dc : V.mem d G.C)
      (edge : V.atPair G.Fl p d ∨ V.atPair G.Fr p d ∨ V.atPair G.Bdy p d) : V.mem d L :=
    (read _).mpr ⟨dc,_,(G.rank.2 _ dc).2,
      (sharp_em_succ_ordinal (ord_mem V.omega_ord iw)).1 _ (bound _ pl) _
        (G.decrease p d (lc _ pl) dc edge)⟩
  have rl := (read _).mpr ⟨rc,_,ri,(V.mem_succ _ _).mpr (.inr rfl)⟩
  obtain ⟨p,b,d,_,pl,be,yes,no,dl,pd,_,_,_,old⟩ :=
    sharp_actual_em_slice_localize G small big sub lc down rl ge fail
  have eq := ((V.mem_succ _ _).mp (bound p pl)).resolve_left
    (fun pi => no ((before _ _ (lc _ pl) be pi).mp yes))
  exact ⟨p,b,d,lc _ pl,be,yes,no,lc _ dl,pd,
    fun _ _ qc ue qp => before _ _ qc ue (eq ▸ qp),fun _ xk => (old _ xk).2⟩

end IU13B2.Dyadic.InternalTree.Loom
