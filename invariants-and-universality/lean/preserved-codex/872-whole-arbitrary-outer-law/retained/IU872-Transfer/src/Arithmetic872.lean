import Turing872

/-!
Internal arithmetic traces used by the number pairing function.
All induction variables are members of the structure's least inductive set.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)
def Iterate (L u b c : V) :=
  ∃ t, M.IsFun t (M.succ b) M.N ∧ M.App t M.zero u ∧ M.App t b c ∧
    ∀ i, M.E i b → ∀ j, M.App t i j →
      ∃ k, M.App t (M.succ i) k ∧ M.App L j k

namespace Model
variable {M} (h : M.Model) {t L a b c d u v : V}

include h
theorem ord_next {n : V} : M.E n (M.succ n) := h.succ.mpr (.inr rfl)

theorem ord_prev {n i : V} (hn : M.E n M.N) (h1 : M.E (M.succ i) (M.succ n)) :
    M.E i n := by
  rcases h.succ.mp h1 with h'|rfl
  · exact (h.nat_props hn).2 _ h' _ h.ord_next
  · exact h.ord_next

theorem ord_step {n i : V} (hn : M.E n M.N) (hi : M.E i n) :
    M.E (M.succ i) (M.succ n) := by
  refine h.nat_ind (fun n => M.E i n → M.E (M.succ i) (M.succ n))
    (by zf_form) (fun e => (h.empty e).elim) ?_ hn hi
  intro n _ ih e
  rcases h.succ.mp e with e|rfl
  · exact h.succ.mpr (.inl (ih e))
  · exact h.succ.mpr (.inr rfl)

theorem ord_zero {n : V} (hn : M.E n M.N) : M.E M.zero (M.succ n) :=
  h.nat_ind (fun i => M.E M.zero (M.succ i)) (by zf_form) h.ord_next
    (fun _ _ hi => h.succ.mpr (.inl hi)) hn

theorem extend_trace (ft : M.IsFun t b M.N) (hc : M.E c M.N) :
    ∃ s, M.IsFun s (M.succ b) M.N ∧ M.App s b c ∧ ∀ i j, M.App t i j → M.App s i j := by
  let p := fun i j => M.App t i j ∨ i = b ∧ j = c
  have tot : ∀ i, M.E i (M.succ b) → ∃ j, M.E j M.N ∧ p i j ∧
      ∀ k, M.E k M.N → p i k → k = j := by
    intro i hi
    rcases h.succ.mp hi with he|rfl
    · obtain ⟨j,hj,tj,uj⟩ := ft.2 _ he
      refine ⟨j,hj,.inl tj,?_⟩
      rintro k _ (tk|⟨rfl,_⟩)
      · exact uj _ tk
      · exact (h.nonmem_self he).elim
    · refine ⟨c,hc,.inr ⟨rfl,rfl⟩,?_⟩
      rintro k _ (tk|⟨_,e⟩)
      · exact (h.nonmem_self (h.app_mem ft tk).1).elim
      · exact e
  obtain ⟨s,fs,es⟩ := h.function _ _ p (by unfold p; zf_form) tot
  refine ⟨s,fs,(es _ _).mpr ⟨h.ord_next,hc,.inr ⟨rfl,rfl⟩⟩,?_⟩
  intro i j tj
  have b' := h.app_mem ft tj
  exact (es _ _).mpr ⟨h.succ.mpr (.inl b'.1),b'.2,.inl tj⟩

theorem iter_zero (L : V) (hu : M.E u M.N) : M.Iterate L u M.zero u := by
  obtain ⟨f,ff,ef⟩ := h.function (M.succ M.zero) M.N (fun _ j => j = u) (by zf_form)
    (fun _ _ => ⟨u,hu,rfl,fun _ _ e => e⟩)
  have e := (ef _ _).mpr ⟨h.ord_next,hu,rfl⟩
  exact ⟨f,ff,e,e,fun _ h0 => (h.empty h0).elim⟩

theorem iter_step (fl : M.IsFun L M.N M.N) (hb : M.E b M.N)
    (p : M.Iterate L u b c) (e : M.App L c d) : M.Iterate L u (M.succ b) d := by
  obtain ⟨t,ft,z,v,r⟩ := p
  obtain ⟨s,fs,sd,w⟩ := h.extend_trace ft (h.app_mem fl e).2
  refine ⟨s,fs,w _ _ z,sd,?_⟩
  intro i hi j sj
  obtain ⟨k,_,tk,_⟩ := ft.2 _ hi
  have eq := h.app_unique fs sj (w _ _ tk)
  subst j
  rcases h.succ.mp hi with hi|rfl
  · obtain ⟨l,tl,kl⟩ := r _ hi _ tk
    exact ⟨l,w _ _ tl,kl⟩
  · have eq' := h.app_unique ft tk v
    subst k
    exact ⟨d,sd,e⟩

theorem iter_total (fl : M.IsFun L M.N M.N) (hu : M.E u M.N) (hb : M.E b M.N) :
    ∃ c, M.E c M.N ∧ M.Iterate L u b c := by
  refine h.nat_ind (fun b => ∃ c, M.E c M.N ∧ M.Iterate L u b c)
    (by unfold Iterate; zf_form) ⟨u,hu,h.iter_zero L hu⟩ ?_ hb
  rintro i hi ⟨j,hj,p⟩
  obtain ⟨k,hk,e,_⟩ := fl.2 _ hj
  exact ⟨k,hk,h.iter_step fl hi p e⟩

theorem iter_unique (fl : M.IsFun L M.N M.N) (hb : M.E b M.N)
    (p : M.Iterate L u b c) (q : M.Iterate L u b d) : c = d := by
  obtain ⟨t,ft,tz,tc,rt⟩ := p
  obtain ⟨s,fs,sz,sd,rs⟩ := q
  let P := fun i => M.E i (M.succ b) → ∀ j k, M.App t i j → M.App s i k → j = k
  have step : ∀ i, M.E i M.N → P i → P (M.succ i) := by
    intro i _ ih hi j k tj sk
    have hi' := h.ord_prev hb hi
    have he := h.succ.mpr (Or.inl hi')
    obtain ⟨v,_,tv,_⟩ := ft.2 _ he
    obtain ⟨w,_,sw,_⟩ := fs.2 _ he
    have ev := ih he _ _ tv sw
    subst w
    obtain ⟨l,tl,vl⟩ := rt _ hi' _ tv
    obtain ⟨m,sm,vm⟩ := rs _ hi' _ sw
    exact (h.app_unique ft tj tl).trans ((h.app_unique fl vl vm).trans (h.app_unique fs sm sk))
  have zero : P M.zero := fun _ _ _ tj sk =>
    (h.app_unique ft tj tz).trans (h.app_unique fs sz sk)
  exact h.nat_ind P (by unfold P; zf_form) zero step hb h.ord_next _ _ tc sd

theorem succ_iter :
    ∃ L, M.IsFun L M.N M.N ∧
      (∀ i, M.E i M.N → M.App L i (M.succ i)) ∧
      ∀ a b c, M.E b M.N → (M.AddTrace a b c ↔ M.Iterate L a b c) := by
  obtain ⟨L,fl,el⟩ := h.function M.N M.N (fun i j => j = M.succ i) (by zf_form)
    (fun i hi => ⟨_,h.ind.2 _ hi,rfl,fun _ _ e => e⟩)
  have sv : ∀ i, M.E i M.N → M.App L i (M.succ i) :=
    fun i hi => (el _ _).mpr ⟨hi,h.ind.2 _ hi,rfl⟩
  refine ⟨L,fl,sv,?_⟩
  intro a b c _
  constructor
  · rintro ⟨t,ft,z,v,r⟩
    exact ⟨t,ft,z,v,fun i hi j tj => ⟨_,r i hi j tj,sv _ (h.app_mem ft tj).2⟩⟩
  · rintro ⟨t,ft,z,v,r⟩
    refine ⟨t,ft,z,v,?_⟩
    intro i hi j tj
    obtain ⟨k,tk,jk⟩ := r i hi j tj
    exact ((el _ _).mp jk).2.2 ▸ tk

theorem add_total (ha : M.E a M.N) (hb : M.E b M.N) :
    ∃ c, M.E c M.N ∧ M.AddTrace a b c ∧ ∀ d, M.AddTrace a b d → d = c := by
  obtain ⟨L,fl,_,e⟩ := h.succ_iter
  obtain ⟨c,hc,p⟩ := h.iter_total fl ha hb
  exact ⟨c,hc,(e _ _ _ hb).mpr p,fun _ q => h.iter_unique fl hb ((e _ _ _ hb).mp q) p⟩

theorem add_peano (ha : M.E a M.N) :
    M.AddTrace a M.zero a ∧
      ∀ b c, M.E b M.N → M.AddTrace a b c → M.AddTrace a (M.succ b) (M.succ c) := by
  obtain ⟨L,fl,sv,e⟩ := h.succ_iter
  refine ⟨(e _ _ _ h.ind.1).mpr (h.iter_zero _ ha),?_⟩
  intro b c hb p
  have hc : M.E c M.N := by
    obtain ⟨t,f,_,v,_⟩ := p
    exact (h.app_mem f v).2
  exact (e _ _ _ (h.ind.2 _ hb)).mpr (h.iter_step fl hb ((e _ _ _ hb).mp p) (sv _ hc))

theorem mul_iter (ha : M.E a M.N) :
    ∃ L, M.IsFun L M.N M.N ∧
      (∀ i j, M.App L i j ↔ M.E i M.N ∧ M.E j M.N ∧ M.AddTrace i a j) ∧
      ∀ b c, M.MulTrace a b c ↔ M.Iterate L M.zero b c := by
  obtain ⟨L,fl,el⟩ := h.function M.N M.N (fun i j => M.AddTrace i a j)
    (by unfold AddTrace; zf_form) (fun i hi => by
      obtain ⟨j,hj,e,u⟩ := h.add_total hi ha
      exact ⟨j,hj,e,fun k _ => u k⟩)
  refine ⟨L,fl,el,?_⟩
  intro b c
  constructor
  · rintro ⟨t,ft,z,v,r⟩
    refine ⟨t,ft,z,v,?_⟩
    intro i hi j tj
    obtain ⟨k,tk,jk⟩ := r i hi j tj
    exact ⟨k,tk,(el _ _).mpr ⟨(h.app_mem ft tj).2,(h.app_mem ft tk).2,jk⟩⟩
  · rintro ⟨t,ft,z,v,r⟩
    refine ⟨t,ft,z,v,?_⟩
    intro i hi j tj
    obtain ⟨k,tk,jk⟩ := r i hi j tj
    exact ⟨k,tk,((el _ _).mp jk).2.2⟩

theorem mul_total (ha : M.E a M.N) (hb : M.E b M.N) :
    ∃ c, M.E c M.N ∧ M.MulTrace a b c ∧ ∀ d, M.MulTrace a b d → d = c := by
  obtain ⟨L,fl,_,e⟩ := h.mul_iter ha
  obtain ⟨c,hc,p⟩ := h.iter_total fl h.ind.1 hb
  exact ⟨c,hc,(e _ _).mpr p,fun _ q => h.iter_unique fl hb ((e _ _).mp q) p⟩

theorem mul_peano (ha : M.E a M.N) :
    M.MulTrace a M.zero M.zero ∧
      ∀ b c d, M.E b M.N → M.MulTrace a b c → M.AddTrace c a d →
        M.MulTrace a (M.succ b) d := by
  obtain ⟨L,fl,el,e⟩ := h.mul_iter ha
  refine ⟨(e _ _).mpr (h.iter_zero _ h.ind.1),?_⟩
  intro b c d hb p q
  have hc : M.E c M.N := by
    obtain ⟨t,f,_,v,_⟩ := p
    exact (h.app_mem f v).2
  have hd : M.E d M.N := by
    obtain ⟨t,f,_,v,_⟩ := q
    exact (h.app_mem f v).2
  exact (e _ _).mpr (h.iter_step fl hb ((e _ _).mp p) ((el _ _).mpr ⟨hc,hd,q⟩))

theorem pair_table_total (ha : M.E a M.N) (hb : M.E b M.N) :
    ∃ c, M.E c M.N ∧ M.Enc h.pairTable a b c ∧
      ∀ d, M.Enc h.pairTable a b d → d = c := by
  by_cases ab : M.E a b
  · obtain ⟨m,hm,am,um⟩ := h.mul_total hb hb
    obtain ⟨c,hc,ac,uc⟩ := h.add_total hm ha
    refine ⟨c,hc,(h.pairTable_spec _ _ _).mpr ⟨ha,hb,hc,.inl ⟨ab,m,am,ac⟩⟩,?_⟩
    intro d ed
    rcases ((h.pairTable_spec _ _ _).mp ed).2.2.2 with ⟨_,n,an,ad⟩|⟨na,_⟩
    · exact uc d (um _ an ▸ ad)
    · exact (na ab).elim
  · obtain ⟨m,hm,am,um⟩ := h.mul_total ha ha
    obtain ⟨n,hn,an,un⟩ := h.add_total hm ha
    obtain ⟨c,hc,ac,uc⟩ := h.add_total hn hb
    refine ⟨c,hc,(h.pairTable_spec _ _ _).mpr ⟨ha,hb,hc,.inr ⟨ab,m,n,am,an,ac⟩⟩,?_⟩
    intro d ed
    rcases ((h.pairTable_spec _ _ _).mp ed).2.2.2 with ⟨a',_⟩|⟨_,k,l,ak,al,ad⟩
    · exact (ab a').elim
    · exact uc d (un _ (um _ ak ▸ al) ▸ ad)

end Model
end IU872.ZF.Ops
