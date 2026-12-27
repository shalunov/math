import TotalBounds1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f Z b z i : M.obj}

theorem Total.zero (h : Total M M.empty M.omega Z Q R f b z)
    (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R) (l : M.Map b Z R) :
    z = Q ↔ ∀ v, M.mem v Z → M.app b v = Q := by
  obtain ⟨n,j,u,hn,⟨⟨m,_⟩,r⟩,k,t⟩ := h
  rcases M.pred _ hn with rfl|⟨d,hd,rfl⟩
  · have eq := (map_at k.1 t).symm.trans (map_at k.1 k.2.1)
    refine ⟨?_,fun _ => eq⟩
    intro _ v hv
    apply Classical.byContradiction
    intro no
    obtain ⟨x,hx,_⟩ := (r _ hv).mp (fun q => no (map_at l q))
    exact M.laws.empty_spec _ hx
  have hit := (M.mem_succ d d).mpr (.inr rfl)
  have h1 := m.2 _ hit
  have ne : M.app b (M.app j d) ≠ Q :=
    fun e => (r _ h1.1).mpr ⟨d,hit,h1.2⟩ (e ▸ (l.2 _ h1.1).2)
  refine ⟨?_,fun eq => (ne (eq _ h1.1)).elim⟩
  intro eq
  have w := (k.step a m l hit hd).symm.trans ((map_at k.1 t).trans eq)
  have v := a.add_bound c (k.1.2 _ hd).1 (l.2 _ h1.1).1
  rw [w] at v
  exact (ne (M.laws.ext _ _ (fun x => ⟨((c _).mp (l.2 _ h1.1).1).sub _,v _⟩))).elim

theorem Total.single (h : Total M M.empty M.omega Z Q R f b z)
    (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R) (l : M.Map b Z R)
    (hi : M.mem i Z) (no : ∀ v, M.mem v Z → v ≠ i → M.app b v = Q) :
    z = M.app b i := by
  by_cases eq : M.app b i = Q
  · rw [eq]
    exact (h.zero a c l).mpr (fun v hv => by
      by_cases g : v = i
      · rw [g,eq]
      · exact no v hv g)
  obtain ⟨n,j,u,hn,⟨⟨m,inj⟩,r⟩,k,t⟩ := h
  obtain ⟨w,hw,_⟩ := (r i hi).mp (fun g => eq (map_at l g))
  obtain ⟨d,hd,rfl⟩ := (M.pred _ hn).resolve_left (nonempty_set hw)
  have all (x) (hx : M.mem x (M.succ d)) : M.app j x = i := by
    have hit := m.2 _ hx
    exact Classical.byContradiction (fun ne => (r _ hit.1).mpr ⟨x,hx,hit.2⟩
      ((no _ hit.1 ne) ▸ (l.2 _ hit.1).2))
  have top := (M.mem_succ d d).mpr (.inr rfl)
  have z' : d = M.empty := by
    apply Classical.byContradiction
    intro v
    obtain ⟨x,hx⟩ := nonempty_of_ne v
    have low := (M.mem_succ d x).mpr (.inl hx)
    have q := inj _ _ low top ((all x low).trans (all d top).symm)
    exact not_self M d (q ▸ hx)
  subst d
  rw [← map_at k.1 t,k.step a m l top hd,all _ top,map_at k.1 k.2.1,a.add_zero_left c (l.2 _ hi).1]

end IU1796.History
