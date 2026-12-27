import TupleAxes16410
/-! GCH gives a single genuine internal host, still below K, for all
metric groups with a given smaller cardinal bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace IU16410.Stage
open ZFCModel DouchaRoster
variable {M : ZFCModel.{0}} {k c I : M.obj}

theorem raise_bound (h : M.InfiniteCard k) (s : M.mem k M.K) (u : M.mem c M.K) :
    ∃ l, M.InfiniteCard l ∧ M.mem l M.K ∧ M.AtMost k l ∧ M.AtMost c l := by
  have ord := M.laws.K_spec.1.1.1
  obtain ⟨d,hc,eq,small⟩ := initial (ord_mem ord u)
  have v : M.mem d M.K := small.elim (fun e => e.symm ▸ u) (fun p => ord.1 _ u _ p)
  rcases compare_ord hc.1 h.1.1 with e|e|e
  · exact ⟨k,h,s,M.refl_bound _,e ▸ small_of_equinum eq⟩
  · exact ⟨k,h,s,M.refl_bound _,ZFCModel.trans (small_of_equinum eq) (sub_bound (h.1.1.1 _ e))⟩
  · have l := hc.1.1 _ e
    exact ⟨d,⟨hc,.inr (h.2.elim (fun p => p ▸ e) (fun p => l _ p))⟩,
      v,sub_bound l,small_of_equinum eq⟩

theorem total_domain (h : M.InfiniteCard k) (u : M.AtMost I k)
    (v : ∀ p, M.mem p I → M.AtMost (dom M p) k) :
    ∃ A, M.AtMost A k ∧ ∀ p, M.mem p I → M.sub (dom M p) A := by
  let U := M.sUnion (M.sUnion (M.sUnion I))
  obtain ⟨A,w⟩ := M.defineSet U (fun x => ∃ p, M.mem p I ∧ M.mem x (dom M p))
    (by stage16410)
  obtain ⟨R,r⟩ := M.defineRel I A (fun p x => M.mem x (dom M p)) (by stage16410)
  have cover (x) (a : M.mem x A) : ∃ p, M.mem p I ∧ M.atPair R p x := by
    obtain ⟨_,p,j,t⟩ := (w _).mp a
    exact ⟨p,j,(r.2 _ _ j a).mpr t⟩
  refine ⟨A,cover_bound h u cover (fun p m B b =>
    ZFCModel.trans (sub_bound (fun x hx => (r.2 _ _ m ((b _).mp hx).1).mp ((b _).mp hx).2))
      (v p m)),?_⟩
  intro p i x a
  refine (w x).mpr ⟨?_,p,i,a⟩
  unfold dom part at a
  split at a
  · rename_i t
    have eq := t.choose_spec.choose_spec
    have sub : M.mem t.choose (M.sUnion (M.sUnion I)) := by
      have b : M.mem (M.singleton t.choose) p := by
        conv => rhs; rw [eq]
        exact (M.laws.pair_spec _ _ _).mpr (.inl rfl)
      exact (M.laws.union_spec _ _).mpr ⟨_,(M.laws.union_spec _ _).mpr ⟨p,i,b⟩,
        (M.singleton_iff_mem _ _).mpr rfl⟩
    exact (M.laws.union_spec _ _).mpr ⟨_,sub,a⟩
  · exact (M.laws.empty_spec _ a).elim

theorem image_bound {G H : GroupCode M} {f}
    (emb : Embedding G H f) (onto : M.Onto f G.carrier H.carrier)
    (a : M.AtMost G.carrier k) : M.AtMost H.carrier k :=
  ZFCModel.trans (sym_bound ⟨_,emb.1.1,emb.2,onto⟩) a

theorem stage_host (gch : M.GCH) (hk : M.InfiniteCard k) (small : M.mem k M.K) :
    ∃ (l : M.obj) (H : GroupCode M) (t e : M.obj),
      M.InfiniteCard l ∧ M.mem l M.K ∧ M.AtMost H.carrier l ∧ BiMetric H t e ∧
      ∀ (G : GroupCode M) (s d : M.obj), BiMetric G s d → M.AtMost G.carrier k →
        Isometric G H d e := by
  obtain ⟨R,c,u,r,valid,all⟩ := valid_bimetric_roster gch hk small
  obtain ⟨I,q⟩ := M.defineSet R (fun p => M.AtMost (dom M p) k) (by stage16410)
  obtain ⟨l,h,s,w,b⟩ := raise_bound hk small u
  have v : M.AtMost I l :=
    ZFCModel.trans (sub_bound (fun p j => ((q p).mp j).1)) (ZFCModel.trans r b)
  obtain ⟨A,a,t⟩ := total_domain h v (fun p m => ZFCModel.trans ((q _).mp m).2 w)
  let D : Family M := ⟨I,A,t,fun p m => valid p ((q p).mp m).1⟩
  obtain ⟨H,t,e,met,z,j⟩ := D.combined h v a
  refine ⟨l,H,t,e,h,s,z,met,?_⟩
  intro G s d m k
  obtain ⟨J,f,u,i,y,o,tests⟩ := all _ _ _ m k
  have w : M.mem (Diagram M J.carrier J.mul J.id J.inv u) I :=
    (q _).mpr ⟨i,by rw [(decode J u).1];exact image_bound y o k⟩
  exact Isometric.comp (H := J) (e := u) ⟨f,y.1,tests⟩ (j J u w)
end IU16410.Stage
