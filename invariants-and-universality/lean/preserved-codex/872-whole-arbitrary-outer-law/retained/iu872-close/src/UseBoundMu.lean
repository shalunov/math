import UseBoundPrim

/-! Zero means an earlier test gave no answer. One means every earlier
test returned nonzero. Two successors of v record the first zero at v. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

variable {o i j s n v g : V}

def BZero (g s i j : V) :=
  ∃ k, M.Enc h.pairTable i j k ∧ h.BHit g s k M.zero
def BNext (g s i j : V) :=
  ∃ k w, M.Enc h.pairTable i j k ∧ h.BHit g s k w ∧ ¬ w = M.zero
def BAlive (g s i n : V) := ∀ j, M.E j n → h.BNext g s i j

theorem balive_s : h.BAlive g s i (M.succ n) ↔ h.BAlive g s i n ∧ h.BNext g s i n := by
  constructor
  · exact fun a => ⟨fun _ e => a _ (h.succ.mpr (.inl e)),a _ h.ord_next⟩
  · rintro ⟨a,b⟩ j hj
    rcases h.succ.mp hj with e|rfl
    · exact a j e
    · exact b

namespace BR
variable {h : M.Model}
noncomputable section

def muStep (g : h.BR o) : h.BR o :=
  let L := L h o
  let R := R h o
  let prev := R.comp R
  let j := L.comp R
  let P := pred h o
  let S := S h o
  let t := g.comp ((L.comp L).pair ((R.comp L).pair j))
  (P.comp prev).test
    (prev.test (Z h o) (t.test (Z h o) ((P.comp t).test (S.comp (S.comp j)) prev))) prev

def muLoop (g : h.BR o) : h.BR o := ((S h o).comp (Z h o)).prim g.muStep

def bsearch (g : h.BR o) : h.BR o :=
  (pred h o).comp (g.muLoop.comp ((I h o).pair ((L h o).comp (L h o))))

variable (G : h.BR o) (s i j v : BN M)

theorem muZero :
    h.BZero G.g s.val i.val j.val ↔ G (h.bp s (h.bp i j)) = h.bs h.bz := by
  apply Iff.trans _ (h.bhit_bn G s (h.bp i j) h.bz)
  refine ⟨?_,fun e => ⟨_,h.benc i j,e⟩⟩
  rintro ⟨k,e,a⟩
  obtain rfl := h.enc_val e (h.benc i j)
  exact a

theorem muNext :
    h.BNext G.g s.val i.val j.val ↔ ∃ w, G (h.bp s (h.bp i j)) = h.bs (h.bs w) := by
  constructor
  · rintro ⟨k,w,e,d,nz⟩
    obtain rfl := h.enc_val e (h.benc i j)
    obtain ⟨hw,eq⟩ := (h.bhit G s (h.bp i j) w).mp d
    obtain ⟨l,hl,rfl⟩ := (h.predecessor hw).resolve_left nz
    exact ⟨⟨l,hl⟩,eq⟩
  · rintro ⟨w,e⟩
    exact ⟨_,_,h.benc i j,(h.bhit_bn G s (h.bp i j) (h.bs w)).mpr e,h.succ_ne_zero⟩

private theorem mu_step (u : BN M) :
    (G.muStep (h.bp (h.bp s i) (h.bp j u)) = h.bs h.bz ↔
      u = h.bs h.bz ∧ h.BNext G.g s.val i.val j.val) ∧
    (G.muStep (h.bp (h.bp s i) (h.bp j u)) = h.bs (h.bs v) ↔
      u = h.bs (h.bs v) ∨ u = h.bs h.bz ∧ j = v ∧ h.BZero G.g s.val i.val j.val) := by
  rw [G.muNext,G.muZero]
  rcases h.bcases u with rfl|⟨u,rfl⟩
  · simp [muStep,test]
  rcases h.bcases u with rfl|⟨u,rfl⟩
  · rcases h.bcases (G (h.bp s (h.bp i j))) with z|⟨a,d⟩
    · simp [muStep,test,z]
    rcases h.bcases a with rfl|⟨a,rfl⟩
    · simp [muStep,test,d]
    · simp [muStep,test,d]
  · simp [muStep,test]

theorem mu_spec (n : BN M) :
    (G.muLoop (h.bp (h.bp s i) n) = h.bs h.bz ↔ h.BAlive G.g s.val i.val n.val) ∧
    ∀ v, G.muLoop (h.bp (h.bp s i) n) = h.bs (h.bs v) ↔
      M.E v.val n.val ∧ h.BZero G.g s.val i.val v.val ∧ h.BAlive G.g s.val i.val v.val := by
  let P := fun n =>
    (h.BHit G.muLoop.g (h.bp s i).val n M.zero ↔ h.BAlive G.g s.val i.val n) ∧
    ∀ v, M.E v M.N → (h.BHit G.muLoop.g (h.bp s i).val n (M.succ v) ↔
      M.E v n ∧ h.BZero G.g s.val i.val v ∧ h.BAlive G.g s.val i.val v)
  have start : P M.zero := by
    constructor
    · exact ⟨fun _ _ e => (h.empty e).elim,fun _ =>
        (h.bhit_bn G.muLoop _ h.bz h.bz).mpr (by simp [muLoop])⟩
    · intro v hv
      apply Iff.trans (h.bhit_bn G.muLoop _ h.bz (h.bs ⟨v,hv⟩))
      simp [muLoop,show ¬ M.E v M.zero from h.empty]
  have step (j) (hj : M.E j M.N) (ih : P j) : P (M.succ j) := by
    let l : BN M := ⟨j,hj⟩
    let w := G.muLoop (h.bp (h.bp s i) l)
    have eq : G.muLoop (h.bp (h.bp s i) (h.bs l)) =
        G.muStep (h.bp (h.bp s i) (h.bp l w)) := by simp [muLoop,w]
    have alive : w = h.bs h.bz ↔ h.BAlive G.g s.val i.val j :=
      (h.bhit_bn G.muLoop _ l h.bz).symm.trans ih.1
    constructor
    · apply Iff.trans (h.bhit_bn G.muLoop _ (h.bs l) h.bz)
      rw [eq,(G.mu_step s i l h.bz w).1,alive,h.balive_s]
    · intro v hv
      let b : BN M := ⟨v,hv⟩
      have found : w = h.bs (h.bs b) ↔
          M.E v j ∧ h.BZero G.g s.val i.val v ∧ h.BAlive G.g s.val i.val v :=
        (h.bhit_bn G.muLoop _ l (h.bs b)).symm.trans (ih.2 v hv)
      apply Iff.trans (h.bhit_bn G.muLoop _ (h.bs l) (h.bs b))
      rw [eq,(G.mu_step s i l b w).2,found,alive]
      constructor
      · rintro (⟨e,a,d⟩|⟨d,e,a⟩)
        · exact ⟨h.succ.mpr (.inl e),a,d⟩
        · have ev : j = v := congrArg Subtype.val e
          exact ⟨h.succ.mpr (.inr ev.symm),ev ▸ a,ev ▸ d⟩
      · rintro ⟨e,a,d⟩
        rcases h.succ.mp e with e|rfl
        · exact .inl ⟨e,a,d⟩
        · exact .inr ⟨d,rfl,a⟩
  have out := h.nat_ind P (by unfold P BAlive BZero BNext BHit Enc; zf_form) start step n.property
  exact ⟨(h.bhit_bn G.muLoop _ n h.bz).symm.trans out.1,
    fun v => (h.bhit_bn G.muLoop _ n (h.bs v)).symm.trans (out.2 _ v.property)⟩

theorem bsearch_spec {q y m a : V} (code : h.BCode q y m a) :
    h.BHit G.bsearch.g a i.val v.val ↔
      M.E v.val m ∧ h.BZero G.g a i.val v.val ∧ h.BAlive G.g a i.val v.val := by
  let t : BN M := ⟨a,h.bcode_nat code⟩
  let n : BN M := ⟨m,code.1⟩
  obtain ⟨p,ep⟩ := code.2.1
  let w : BN M := ⟨p,((h.pairTable_spec _ _ _).mp ep).2.1⟩
  have te : t = h.bp n w := Subtype.ext (h.enc_val ep (h.benc n w))
  have lt : L h o t = n := by rw [te,l]
  apply Iff.trans (h.bhit_bn G.bsearch t i v)
  apply Iff.trans _ ((G.mu_spec t i n).2 v)
  simp only [bsearch,comp_app,pair_app,ii,l,lt]
  rcases h.bcases (G.muLoop (h.bp (h.bp t i) n)) with z|⟨a,e⟩
  · simp [z]
  · simp [e]

end
end BR

variable {q y f : V} {G : h.BR o}

private def Early (g i j : V) :=
  ∃ k w, M.Enc h.pairTable i j k ∧ M.App g k w ∧ ¬ w = M.zero

private theorem early_run (pg : M.Partial g) (tg : h.BTrack q y g G.g)
    (hi : M.E i M.N) (hj : M.E j M.N) :
    h.BRun q y (h.Early g i j) (fun _ s => h.BNext G.g s i j) := by
  obtain ⟨k,hk,e,_⟩ := h.pair_table_total hi hj
  apply h.bmap (h.bex (fun w : BN M => M.App g k w.val ∧ ¬ w.val = M.zero)
    (fun w _ s => h.BHit G.g s k w.val ∧ ¬ w.val = M.zero)
    (fun w => h.band (tg _ _ hk w.property) (h.bconst (fun _ _ _ => Iff.rfl))))
  · refine ⟨fun ⟨w,a,b⟩ => ⟨k,w.val,e,a,b⟩,?_⟩
    rintro ⟨l,w,d,a,b⟩
    obtain rfl := h.enc_val e d
    exact ⟨⟨w,(h.use_mem pg a).2⟩,a,b⟩
  · intro n s _
    refine ⟨fun ⟨w,a,b⟩ => ⟨k,w.val,e,a,b⟩,?_⟩
    rintro ⟨l,w,d,a,b⟩
    obtain rfl := h.enc_val e d
    exact ⟨⟨w,h.bhit_mem a⟩,a,b⟩

private theorem alive_run (pg : M.Partial g) (tg : h.BTrack q y g G.g)
    (hi : M.E i M.N) (hv : M.E v M.N) :
    h.BRun q y (∀ j, M.E j v → h.Early g i j) (fun _ s => h.BAlive G.g s i v) := by
  let P := fun v => h.BRun q y (∀ j, M.E j v → h.Early g i j)
    (fun _ s => h.BAlive G.g s i v)
  refine h.nat_ind P (by unfold P BRun BAlive BNext Early BCode BHit Sub Enc; zf_form) ?_ ?_ hv
  · exact h.bconst fun _ _ _ => ⟨fun _ _ e => (h.empty e).elim,fun _ _ e => (h.empty e).elim⟩
  intro j hj ih
  apply h.bmap (h.band ih (h.early_run pg tg hi hj)) _ (fun _ _ _ => h.balive_s.symm)
  constructor
  · rintro ⟨a,b⟩ l hl
    rcases h.succ.mp hl with e|rfl
    · exact a _ e
    · exact b
  · exact fun p => ⟨fun _ e => p _ (h.succ.mpr (.inl e)),p _ h.ord_next⟩

private theorem zero_run (tg : h.BTrack q y g G.g)
    (hi : M.E i M.N) (hv : M.E v M.N) :
    h.BRun q y (∃ k, M.Enc h.pairTable i v k ∧ M.App g k M.zero)
      (fun _ s => h.BZero G.g s i v) := by
  obtain ⟨k,hk,e,_⟩ := h.pair_table_total hi hv
  apply h.bmap (tg _ _ hk h.ind.1)
  · refine ⟨fun a => ⟨k,e,a⟩,?_⟩
    rintro ⟨l,d,a⟩
    obtain rfl := h.enc_val e d
    exact a
  · intro n s _
    refine ⟨fun a => ⟨k,e,a⟩,?_⟩
    rintro ⟨l,d,a⟩
    obtain rfl := h.enc_val e d
    exact a

/-- A successful search waits for all earlier nonzero answers, even at a
nonstandard internal index. The stage length also bounds the search itself. -/
theorem bsearch_rule (pg : M.Partial g) (tg : h.BTrack q y g G.g)
    (ef : M.SearchRule h.pairTable g f) : h.BTrack q y f G.bsearch.g := by
  intro i v hi hv
  have bound : h.BRun q y True (fun n _ => M.E v n) :=
    ⟨fun _ _ _ e => ⟨trivial,fun _ _ _ sub => sub _ e⟩,
      fun _ => ⟨_,h.ind.2 _ hv,fun _ _ _ sub => sub _ h.ord_next⟩⟩
  apply h.bmap (h.band bound (h.band (h.zero_run tg hi hv) (h.alive_run pg tg hi hv)))
  · exact (and_iff_right trivial).trans (ef i v).symm
  · exact fun _ _ c => (G.bsearch_spec ⟨i,hi⟩ ⟨v,hv⟩ c).symm

end IU872.ZF.Ops.Model
