import UseBoundRun

/-! At a primitive recursion node, a missing value at any earlier stage
must force the result to remain absent. The proof proceeds inside the
model by cutting and extending the original computation trace. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

variable {o q y f g a v b n : V}

private theorem btrace_zero (hv : M.E v M.N) :
    M.PrimTrace h.pairTable g a b M.zero v ↔ M.App g b v := by
  constructor
  · rintro ⟨_,ft,tv,⟨u,gu,tu⟩,_⟩
    exact h.app_unique ft tu tv ▸ gu
  · intro gv
    obtain ⟨t,ft,et⟩ := h.const_fun (M.succ M.zero) hv
    exact ⟨t,ft,et _ h.ord_next,⟨v,gv,et _ h.ord_next⟩,fun _ e => (h.empty e).elim⟩

private theorem btrace_next (b n v : BN M) :
    M.PrimTrace h.pairTable g a b.val (M.succ n.val) v.val ↔
      ∃ u : BN M, M.PrimTrace h.pairTable g a b.val n.val u.val ∧
        M.App a (h.bp b (h.bp n u)).val v.val := by
  constructor
  · rintro ⟨t,ft,tv,⟨z,gz,tz⟩,step⟩
    obtain ⟨u,j,k,w,tu,ej,ek,aw,tw⟩ := step _ h.ord_next
    let l : BN M := ⟨u,(h.app_mem ft tu).2⟩
    obtain rfl := h.enc_val ej (h.benc n l)
    obtain rfl := h.enc_val ek (h.benc b (h.bp n l))
    obtain rfl := h.app_unique ft tw tv
    obtain ⟨s,fs,st⟩ := h.dyadic_restrict
      (show M.Sub (M.succ n.val) (M.succ (M.succ n.val)) from fun _ e => h.succ.mpr (.inl e)) ft
    have cut {i r} (hi : M.E i (M.succ n.val)) (e : M.App t i r) : M.App s i r := by
      obtain ⟨d,_,sd,_⟩ := fs.2 _ hi
      exact h.app_unique ft (show M.App t i d from st _ sd) e ▸ sd
    refine ⟨l,⟨s,fs,cut h.ord_next tu,⟨z,gz,cut (h.ord_zero n.property) tz⟩,?_⟩,aw⟩
    intro i hi
    have hs := h.succ.mpr (.inl hi)
    obtain ⟨u,j,k,w,x,y,z,r,t⟩ := step _ hs
    exact ⟨u,j,k,w,cut hs x,y,z,r,cut (h.succ_below n.property hi) t⟩
  · rintro ⟨u,⟨t,ft,tu,⟨z,gz,tz⟩,step⟩,av⟩
    obtain ⟨s,fs,sv,sub⟩ := h.extend_trace ft v.property
    refine ⟨s,fs,sv,⟨z,gz,sub _ _ tz⟩,?_⟩
    intro i hi
    rcases h.succ.mp hi with hi|rfl
    · obtain ⟨u,j,k,w,x,y,z,r,t⟩ := step _ hi
      exact ⟨u,j,k,w,sub _ _ x,y,z,r,sub _ _ t⟩
    · exact ⟨_,_,_,_,sub _ _ tu,h.benc n u,h.benc b _,av,sv⟩

namespace BR
variable {h : M.Model}
noncomputable section

def bnext (a : h.BR o) : h.BR o :=
  let L := L h o
  let R := R h o
  let u := R.comp R
  u.test (Z h o) (a.comp ((L.comp L).pair
    ((R.comp L).pair ((L.comp R).pair ((pred h o).comp u)))))

def bprim (g a : h.BR o) : h.BR o :=
  let L := L h o
  let R := R h o
  (g.prim a.bnext).comp ((L.pair (L.comp R)).pair (R.comp R))

theorem bprim_zero (g a : h.BR o) (s b v : BN M) :
    h.BHit (g.bprim a).g s.val (h.bp b h.bz).val v.val ↔ h.BHit g.g s.val b.val v.val := by
  simp only [h.bhit_bn,bprim,comp_app,pair_app,l,r,prim_z]

theorem bprim_next (g a : h.BR o) (s b n v : BN M) :
    h.BHit (g.bprim a).g s.val (h.bp b (h.bs n)).val v.val ↔
      ∃ u : BN M, h.BHit (g.bprim a).g s.val (h.bp b n).val u.val ∧
        h.BHit a.g s.val (h.bp b (h.bp n u)).val v.val := by
  have e : g.bprim a (h.bp s (h.bp b (h.bs n))) =
      a.bnext (h.bp (h.bp s b) (h.bp n (g.bprim a (h.bp s (h.bp b n))))) := by
    simp [bprim]
  rw [h.bhit_bn,e]
  constructor
  · intro t
    rcases h.bcases (g.bprim a (h.bp s (h.bp b n))) with z|⟨u,d⟩
    · simp [bnext,test,z] at t
    simp [bnext,test,d] at t
    exact ⟨u,(h.bhit_bn _ _ _ _).mpr d,(h.bhit_bn _ _ _ _).mpr t⟩
  · rintro ⟨u,p,d⟩
    simp [bnext,test,(h.bhit_bn _ _ _ _).mp p,(h.bhit_bn _ _ _ _).mp d]

end
end BR

private theorem btrace_run {G A : h.BR o}
    (tg : h.BTrack q y g G.g) (ta : h.BTrack q y a A.g)
    (b : BN M) (hn : M.E n M.N) :
    ∀ i v, M.Enc h.pairTable b.val n i → M.E v M.N →
      h.BRun q y (M.PrimTrace h.pairTable g a b.val n v)
        (fun _ s => h.BHit (G.bprim A).g s i v) := by
  let P := fun n => ∀ i v, M.Enc h.pairTable b.val n i → M.E v M.N →
    h.BRun q y (M.PrimTrace h.pairTable g a b.val n v)
      (fun _ s => h.BHit (G.bprim A).g s i v)
  refine h.nat_ind P (by unfold P PrimTrace BRun BCode BHit Sub Enc; zf_form) ?_ ?_ hn
  · intro i v e hv
    obtain rfl := h.enc_val e (h.benc b h.bz)
    exact h.bmap (tg _ _ b.property hv) (h.btrace_zero hv).symm
      (fun _ _ c => (G.bprim_zero A ⟨_,h.bcode_nat c⟩ b ⟨v,hv⟩).symm)
  intro j hj ih i v e hv
  let l : BN M := ⟨j,hj⟩
  obtain rfl := h.enc_val e (h.benc b (h.bs l))
  apply h.bmap (h.bex (fun u : BN M => M.PrimTrace h.pairTable g a b.val j u.val ∧
      M.App a (h.bp b (h.bp l u)).val v)
    (fun u _ s => h.BHit (G.bprim A).g s (h.bp b l).val u.val ∧
      h.BHit A.g s (h.bp b (h.bp l u)).val v)
    (fun u => h.band (ih _ _ (h.benc b l) u.property) (ta _ _ (h.bp b (h.bp l u)).property hv)))
  · exact (h.btrace_next b l ⟨v,hv⟩).symm
  · exact fun _ _ c => (G.bprim_next A ⟨_,h.bcode_nat c⟩ b l ⟨v,hv⟩).symm

theorem bprim_rule {G A : h.BR o}
    (tg : h.BTrack q y g G.g) (ta : h.BTrack q y a A.g)
    (ef : ∀ i v, M.App f i v ↔ ∃ b n, M.Enc h.pairTable b n i ∧ M.PrimTrace h.pairTable g a b n v) :
    h.BTrack q y f (G.bprim A).g := by
  intro i v hi hv
  obtain ⟨b,n,e,_⟩ := h.unpair_total hi
  obtain ⟨hb,hn,_⟩ := (h.pairTable_spec _ _ _).mp e
  apply h.bmap (h.btrace_run tg ta ⟨b,hb⟩ hn i v e hv) _ (fun _ _ _ => Iff.rfl)
  rw [ef]
  refine ⟨fun u => ⟨b,n,e,u⟩,?_⟩
  rintro ⟨b',n',d,tr⟩
  obtain ⟨rfl,rfl⟩ := h.enc_inj e d
  exact tr

end IU872.ZF.Ops.Model
