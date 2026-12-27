import UseVote
import UseBound

/-! A total bounded test can be searched on the model's own omega.
The test graph, the least successful stage and the recovered bit graph
all live in the existing recursive class. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 3000000

variable {v f a n k c F d : V}
include h

private theorem seek_min (hn : M.E n M.N)
    (zero : ∃ j, M.Enc h.pairTable a n j ∧ M.App f j M.zero) :
    ∃ m, M.E m M.N ∧ (∃ j, M.Enc h.pairTable a m j ∧ M.App f j M.zero) ∧
      ∀ i, M.E i m → ¬ ∃ j, M.Enc h.pairTable a i j ∧ M.App f j M.zero := by
  let p := fun m => ∃ j, M.Enc h.pairTable a m j ∧ M.App f j M.zero
  let s := fun m => p m → ∃ l, M.E l M.N ∧ p l ∧ ∀ i, M.E i l → ¬ p i
  have down (r) (hr : M.E r M.N) (ih : ∀ j, M.E j r → s j) : s r := by
    intro z
    by_cases e : ∃ i, M.E i r ∧ p i
    · obtain ⟨i,hi,u⟩ := e
      exact ih _ hi u
    · exact ⟨r,hr,z,fun _ b t => e ⟨_,b,t⟩⟩
  have all : ∀ j, M.E j n → s j := by
    refine h.nat_ind (fun r => ∀ j, M.E j r → s j) (by unfold s p Enc; zf_form)
      (fun _ e => (h.empty e).elim) ?_ hn
    intro r hr ih j hj
    rcases h.succ.mp hj with e|rfl
    · exact ih _ e
    · exact down _ hr ih
  exact down _ hn all zero

theorem seek_total (r : h.BR v)
    (ok : ∀ a : BN M, ∃ n : BN M, r (h.bp a n) = h.bz) :
    ∃ s : h.BR v, M.SearchRule h.pairTable r.g s.g ∧
      ∀ a : BN M, r (h.bp a (s a)) = h.bz := by
  let p := fun a n => (∃ k, M.Enc h.pairTable a n k ∧ M.App r.g k M.zero) ∧
    ∀ i, M.E i n → ∃ k w, M.Enc h.pairTable a i k ∧ M.App r.g k w ∧ ¬ w = M.zero
  have neg (a n m) (an : p a n) (am : p a m) (mn : M.E m n) : False := by
    obtain ⟨k,w,e,g,nz⟩ := an.2 _ mn
    obtain ⟨j,u,t⟩ := am.1
    obtain rfl := h.enc_val e u
    exact nz (h.app_unique r.rt.1 g t)
  have tot (a) (ha : M.E a M.N) : ∃ n, M.E n M.N ∧ p a n ∧
      ∀ j, M.E j M.N → p a j → j = n := by
    let b : BN M := ⟨a,ha⟩
    obtain ⟨n,z⟩ := ok b
    have test : M.App r.g (h.bp b n).val M.zero := by
      have u := r.app (h.bp b n)
      rw [z] at u
      exact u
    obtain ⟨m,hm,zero,no⟩ := h.seek_min n.property ⟨_,h.benc b n,test⟩
    have good : p a m := by
      refine ⟨zero,?_⟩
      intro i hi
      obtain ⟨k,hk,enc,_⟩ := h.pair_table_total ha ((h.nat_props hm).1 _ hi)
      obtain ⟨w,_,rw,_⟩ := r.rt.1.2 _ hk
      exact ⟨_,_,enc,rw,fun e => no _ hi ⟨_,enc,e ▸ rw⟩⟩
    refine ⟨m,hm,good,?_⟩
    intro j hj gj
    rcases h.compare_nat hj hm with e|e
    · exact (neg _ _ _ good gj e).elim
    · exact ((h.succ.mp e).resolve_left (neg _ _ _ gj good)).symm
  obtain ⟨s,fs,es⟩ := h.function M.N M.N p (by unfold p Enc; zf_form) tot
  have rule : M.SearchRule h.pairTable r.g s := by
    intro a n
    refine (es _ _).trans ⟨fun a => a.2.2,fun u => ?_⟩
    obtain ⟨_,enc,_⟩ := u.1
    obtain ⟨ha,hn,_⟩ := (h.pairTable_spec _ _ _).mp enc
    exact ⟨ha,hn,u⟩
  have le : h.TuringLe s v := fun C hc hv => hc s (h.cone_partial fs)
    (.inr (.inr ⟨r.g,r.rt.2 _ hc hv,rule⟩))
  let b : h.BR v := ⟨s,fs,le⟩
  refine ⟨b,rule,?_⟩
  intro a
  obtain ⟨k,e,t⟩ := ((rule _ _).mp (b.app a)).1
  exact r.eq _ _ (h.enc_val e (h.benc a (b a)) ▸ t)

/-- Stop at the first nonzero stage result. No monotonicity of
the stages is required. All nonzero answers must be correct. -/
theorem seek_tape (hc : M.E c h.tape) (r : h.BR v)
    (spec : ∀ i b, M.App c i b ↔ ∃ n, h.BHit r.g i n b) : h.TuringLe c v := by
  let one := (BR.S h v).comp (BR.Z h v)
  let check := r.test one (BR.Z h v)
  have good (a : BN M) : ∃ n : BN M, check (h.bp a n) = h.bz := by
    obtain ⟨b,_,ab,_⟩ := (h.space_iff.mp hc).2 _ a.property
    obtain ⟨n,e⟩ := (spec _ _).mp ab
    let m : BN M := ⟨n,(h.bhit_args e).2⟩
    obtain ⟨_,eq⟩ := (h.bhit r a m b).mp e
    exact ⟨m,(BR.test_s eq).trans (BR.z _)⟩
  obtain ⟨s,_,yes⟩ := h.seek_total check good
  let res := (BR.pred h v).comp (r.comp ((BR.I h v).pair s))
  have answer (a : BN M) : M.App c a.val (res a).val := by
    rcases h.bcases (r (h.bp a (s a))) with eq|⟨b,eq⟩
    · have e := yes a
      unfold check at e
      rw [BR.test_z eq] at e
      simp [one] at e
    · have hit := (spec _ _).mpr ⟨_,(h.bhit_bn r a (s a) b).mpr eq⟩
      simp only [res,BR.comp_app,BR.pair_app,BR.ii,eq,BR.pred_s]
      exact hit
  have eq : res.g = c := by
    apply h.fun_ext res.rt.1 (h.space_iff.mp (h.tape_sub _ hc))
    intro i hi b ib
    exact h.app_unique res.rt.1 (res.app ⟨i,hi⟩) ib ▸ answer ⟨i,hi⟩
  exact eq ▸ res.rt.2


def VoteSearchFailure :=
  ∃ v c F n d, M.E v h.tape ∧ M.E c h.tape ∧ h.UProgram F ∧
    M.E n M.N ∧ M.IsFun d n M.two ∧ ¬ h.TuringLe c v ∧
    (∀ i b, M.App c i b ↔ h.Vote F v n d i b) ∧
    ¬ ∃ r : h.BR v, ∀ i b, h.Vote F v n d i b ↔ ∃ m, h.BHit r.g i m b

theorem vote_search_failure (bad : h.VoteFailure) : h.VoteSearchFailure := by
  obtain ⟨v,c,F,n,d,hv,hc,u,hn,fd,no,eq⟩ := bad
  refine ⟨v,c,F,n,d,hv,hc,u,hn,fd,no,eq,?_⟩
  rintro ⟨r,e⟩
  exact no (h.seek_tape hc r (fun i b => (eq i b).trans (e i b)))

end IU872.ZF.Ops.Model

