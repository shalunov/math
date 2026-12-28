import IU13BNativePackedFieldMap

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def PackedTrack.reads (p : PackedTrack M) (l r z a x f : M.obj) :=
  BitsAt M l p.n p.l ∧ BitsAt M r p.n p.r ∧ BitsAt M z p.n p.z ∧
    BitsAt M a p.n p.a ∧ BitsAt M x p.n p.x ∧ M.sub p.g f

def FusedPackedChain (M : ZFCModel.{0}) (κ S l r z a x f : M.obj) :=
  real M l ∧ real M r ∧ real M z ∧ real M a ∧ real M x ∧ M.Map f M.omega κ ∧
    ∃ d, M.Map d M.omega M.omega ∧
      (∀ n, M.mem n M.omega → M.mem (M.app d n) (M.app d (M.succ n))) ∧
      ∀ n, M.mem n M.omega → ∃ p : PackedTrack M,
        p.code = M.app S n ∧ p.n = M.app d n ∧ p.reads l r z a x f

/-- Fuse every displayed and auxiliary track of one actual internal
descending chain into genuine tapes in that same model. -/
theorem actual_fused_packed_chain {κ T S : M.obj} (s : M.Map S M.omega T)
    (typed : PackedTracks M κ T)
    (step : ∀ n, M.mem n M.omega → PackedCodedNext M (M.app S n) (M.app S (M.succ n))) :
    ∃ l r z a x f, FusedPackedChain M κ S l r z a x f := by
  classical
  obtain ⟨B,bp⟩ := M.cartesian M.omega κ
  have existsTrack (i : M.obj) : ∃ p : PackedTrack M, M.mem i M.omega →
      p.code = M.app S i ∧ p.ok κ := by
    by_cases hi : M.mem i M.omega
    · obtain ⟨p,eq,pok⟩ := typed _ (s.2 _ hi).1
      exact ⟨p,fun _ => ⟨eq.symm,pok⟩⟩
    · exact ⟨⟨M.empty,M.empty,M.empty,M.empty,M.empty,M.empty,M.empty⟩,fun h => (hi h).elim⟩
  choose p ps using existsTrack
  have pn n (nw : M.mem n M.omega) : (p n).next (p (M.succ n)) := by
    apply (packed_coded_next_iff _ _).mp
    rw [(ps n nw).1,(ps _ (M.laws.infinity.1.2 _ nw)).1]
    exact step n nw
  obtain ⟨d,dm,dr⟩ := packed_field_map s typed .level (fun _ _ h => h.1)
  have dl n (nw : M.mem n M.omega) : M.app d n = (p n).n := dr _ nw _ (ps _ nw).1
  have adj n (nw : M.mem n M.omega) : M.mem (M.app d n) (M.app d (M.succ n)) := by
    rw [dl _ nw,dl _ (M.laws.infinity.1.2 _ nw),(pn _ nw).1]
    exact (M.mem_succ _ _).mpr (.inr rfl)
  have bit (c : PackedField)
      (hs : ∀ q : PackedTrack M, q.ok κ → M.sub (c.field q) q.n)
      (cn : ∀ q t : PackedTrack M, q.next t → BitsAt M (c.field t) q.n (c.field q)) :
      ∃ w, real M w ∧ ∀ n, M.mem n M.omega → BitsAt M w (p n).n (c.field (p n)) := by
    obtain ⟨G,gm,gr⟩ := packed_field_map s typed c
      (fun _ _ h => packed_bit_bound h.1 (hs _ h))
    have ev n (nw : M.mem n M.omega) : M.app G n = c.field (p n) := gr _ nw _ (ps _ nw).1
    obtain ⟨w,wr,wb⟩ := native_omega_bits_union gm dm
      (fun n nw => by rw [dl _ nw,ev _ nw]; exact hs _ (ps _ nw).2)
      (fun n nw => by rw [dl _ nw,ev _ nw,ev _ (M.laws.infinity.1.2 _ nw)]; exact cn _ _ (pn _ nw))
      adj
    refine ⟨w,wr,fun n nw => ?_⟩
    simpa only [dl _ nw,ev _ nw] using wb n nw
  obtain ⟨l,lr,lb⟩ := bit .left (fun _ h => h.2.1) (fun _ _ h => h.2.1)
  obtain ⟨r,rr,rb⟩ := bit .right (fun _ h => h.2.2.1) (fun _ _ h => h.2.2.1)
  obtain ⟨z,zr,zb⟩ := bit .witness (fun _ h => h.2.2.2.1) (fun _ _ h => h.2.2.2.1)
  obtain ⟨a,ar,ab⟩ := bit .base (fun _ h => h.2.2.2.2.1) (fun _ _ h => h.2.2.2.2.1)
  obtain ⟨x,xr,xb⟩ := bit .section (fun _ h => h.2.2.2.2.2.1) (fun _ _ h => h.2.2.2.2.2.1)
  obtain ⟨G,gm,gr⟩ := packed_field_map s typed .rank
    (fun _ _ h => packed_rank_bound bp h.1 h.2.2.2.2.2.2)
  have ev n (nw : M.mem n M.omega) : M.app G n = (p n).g := gr _ nw _ (ps _ nw).1
  obtain ⟨f,fm,fr⟩ := native_omega_maps_union gm dm
    (fun n nw => by rw [dl _ nw,ev _ nw]; exact (ps _ nw).2.2.2.2.2.2.2)
    (fun n nw => by rw [ev _ nw,ev _ (M.laws.infinity.1.2 _ nw)]; exact (pn _ nw).2.2.2.2.2.2)
    adj
  refine ⟨l,r,z,a,x,f,lr,rr,zr,ar,xr,fm,d,dm,adj,fun n nw => ?_⟩
  exact ⟨p n,(ps _ nw).1,(dl _ nw).symm,lb _ nw,rb _ nw,zb _ nw,ab _ nw,xb _ nw,(ev _ nw) ▸ fr _ nw⟩

end IU13B1.NativeProjection

