import SharpActualEMOrdinalReturn
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 31000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i u d W Q D F T K O C E S a b y m : V.obj}
  {H : V.obj → Prop}

/-- Agreement of a whole row of pushed trials after a prefix match.
The bound supplied by the actual reader has this property. -/
def sharpEMBodyBound (V : ZFCModel.{0}) (d m : V.obj) :=
  V.mem m V.omega ∧ ∀ A W D F T a b,
    sharpEMTicketFrame V A W D F T → V.Map a V.omega W → V.Map b V.omega W →
    (∀ h, V.mem h m → V.app a h = V.app b h) →
    ∀ x, V.mem x W → (sharpEMInst V W T d a x ↔ sharpEMInst V W T d b x)

theorem sharp_actual_em_body_bound (G : SharpEMDecoder V) (dc : V.mem d G.C) :
    ∃ m, sharpEMBodyBound V d m := by
  obtain ⟨n,nw,read⟩ := sharp_actual_em_instance_prefix G dc
  exact ⟨n,nw,read⟩

theorem sharpEMBodyBound.failure (bound : sharpEMBodyBound V d m)
    (f : sharpEMTicketFrame V A W D F T) (am : V.Map a V.omega W)
    (bm : V.Map b V.omega W) (same : ∀ h, V.mem h m → V.app a h = V.app b h) :
    sharpEMLeastFailure V W Q T d a y ↔ sharpEMLeastFailure V W Q T d b y := by
  have read := bound.2 _ _ _ _ _ _ _ f am bm same
  unfold sharpEMLeastFailure
  refine and_congr_right fun yw => and_congr (not_congr (read _ yw)) ?_
  exact forall_congr' fun z => imp_congr_right fun zw =>
    imp_congr (not_congr (read _ zw)) Iff.rfl

theorem sharp_actual_em_pad_fixed (am : V.Map a V.omega K) (ak : V.mem A K)
    (mw : V.mem m V.omega) (fixed : sharpEMFixedPart V A γ a m) :
    ∃ b, V.Map b V.omega K ∧ (∀ h, V.mem h m → V.app a h = V.app b h) ∧
      ∀ n, V.mem n V.omega → sharpEMFixedPart V A γ b n := by
  obtain ⟨b,r⟩ := V.relate V.omega K (push a (push m (V.env A)))
    (fun s => (V.mem (s 0) (s 3) ∧ V.atPair (s 2) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 3) ∧ s 1 = s 4)) (by int16410)
  change V.Rel V.omega K b (fun h x => (V.mem h m ∧ V.atPair a h x) ∨
    (¬ V.mem h m ∧ x = A)) at r
  obtain ⟨bm,_⟩ := r.map (fun h hw => by
    by_cases hn : V.mem h m
    · exact ⟨_,(am.2 _ hw).1,.inl ⟨hn,(am.2 _ hw).2⟩,
        fun _ _ q => q.elim (fun t => (map_at am t.2).symm) (fun t => (t.1 hn).elim)⟩
    · exact ⟨_,ak,.inr ⟨hn,rfl⟩,
        fun _ _ q => q.elim (fun t => (hn t.1).elim) And.right⟩)
  have same (h) (hm : V.mem h m) : V.app a h = V.app b h := by
    have hw := V.omega_ord.1 _ mw _ hm
    exact (map_at bm ((r.2 _ _ hw (am.2 _ hw).1).mpr (.inl ⟨hm,(am.2 _ hw).2⟩))).symm
  refine ⟨_,bm,same,?_⟩
  intro n nw h hn
  by_cases hm : V.mem h m
  · rw [← same h hm]
    exact fixed h hm
  exact .inl (map_at bm ((r.2 _ _ (V.omega_ord.1 _ nw _ hn) ak).mpr (.inr ⟨hm,rfl⟩)))

/-- A necessary alternative for an actual escaped value. The first
branch must survive every sufficient read prefix. The second excludes
all ordinal counterexamples. The last gives a specific lower discrepancy
at every early realization, with exactly the original assignment. -/
def sharpEMEscapeCases (G : SharpEMDecoder V) (A γ σ L i v W T d a : V.obj) :=
  (∀ m, sharpEMBodyBound V d m → ∃ h, V.mem h m ∧
    V.app a h ≠ A ∧ ¬ V.mem (V.app a h) (V.succ γ)) ∨
  (∀ z, V.mem z v → sharpEMInst V W T d a z) ∨
  (¬ sharpEMUniversal G d ∧
    (∃ u U, V.mem u v ∧ sharpEMRealizingLevel V A γ σ σ L L i u U) ∧
    ∀ u U R N B P, V.mem u v → sharpEMRealizingLevel V A γ σ σ L L i u U →
      sharpEMCutFrame V A u U R N B P →
      ∃ x, V.mem γ x ∧ V.mem x i ∧ ¬ sharpEMInst V U P d a x ∧ sharpEMInst V W T d a x)

theorem SharpEMRealizationTest.cases_of_escape (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (dc : V.mem d G.C) (iy : V.mem i Y)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A v W Q D F T)
    (am : V.Map a V.omega K) (fail : sharpEMLeastFailure V W Q T d a y)
    (out : ¬ V.mem y K) : sharpEMEscapeCases G A γ σ L i v W T d a := by
  obtain ⟨_,gi,iv,_⟩ := q.ord iy
  obtain ⟨_,ak,ik,_⟩ := sharp_actual_em_history_mark q.facts.mark f.1.1 gi
    (sharp_actual_em_order_last f.1.2)
  have kw := sharp_actual_em_cut_sub f g iv
  have aw := sharp_em_map_widen am kw
  by_cases hit : ∃ z, V.mem z v ∧ ¬ sharpEMInst V W T d a z
  case neg =>
    exact .inr (.inl (fun z zv => Classical.byContradiction fun no => hit ⟨z,zv,no⟩))
  by_cases fixed : ∃ m, sharpEMBodyBound V d m ∧ sharpEMFixedPart V A γ a m
  case neg =>
    left
    intro m bound
    apply Classical.byContradiction
    intro none
    exact fixed ⟨m,bound,fun h hm => Classical.byContradiction fun neither =>
      none ⟨h,hm,fun e => neither (.inl e),fun e => neither (.inr e)⟩⟩
  obtain ⟨m,bound,old⟩ := fixed
  obtain ⟨b,bm,same,padded⟩ := sharp_actual_em_pad_fixed am ak bound.1 old
  have bw := sharp_em_map_widen bm kw
  have fb := (bound.failure g.2 aw bw same).mp fail
  obtain ⟨z,zv,miss⟩ := hit
  have vw := (sharp_actual_em_history_mark q.facts.mark g.1.1 (q.tail.ord _ q.hv).2
    (sharp_actual_em_order_last g.1.2)).2.2.1
  have read := bound.2 _ _ _ _ _ _ _ g.2 aw bw same
  obtain ⟨n,nw,ret⟩ := q.ordinal_return G dc
  obtain ⟨neg,real,each⟩ := (ret _ _ _ _ _ _ _ _ _ _ _ _ _ iy f g bm (padded _ nw) fb
    ⟨z,zv,fun yes => miss ((read _ (vw _ zv)).mpr yes)⟩).resolve_left out
  refine .inr (.inr ⟨neg,real,?_⟩)
  intro u U R N B P uv low frame
  obtain ⟨x,gx,xi,no,yes⟩ := each _ _ _ _ _ _ uv low frame
  have ku := sharp_actual_em_cut_sub f frame low.height.2.1
  have oldRead := bound.2 _ _ _ _ _ _ _ frame.2 (sharp_em_map_widen am ku)
    (sharp_em_map_widen bm ku) same
  exact ⟨x,gx,xi,fun e => no ((oldRead _ (ku _ (ik _ xi))).mp e),
    (read _ (kw _ (ik _ xi))).mpr yes⟩

end IU13B2.Dyadic.InternalTree.Loom
