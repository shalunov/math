import Tape872

/-!
Internal diagonal compactness. A strictly causal map chooses a zero bit
whenever that extension occurs at unbounded stages. Its fixed point is
an internal tape. Induction inside the model proves that each prefix
occurs arbitrarily late. A second internal induction bounds the indices
of each rectangular window under the model's arithmetic pairing.
-/

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model) {I i j n m f g k : V}
set_option maxHeartbeats 3000000

include h in
private theorem compact_bound (hn : M.E n M.N) (hm : M.E m M.N) :
    ∃ b, M.E b M.N ∧ M.Sub n b ∧ M.Sub m b := by
  rcases h.compare_nat hn hm with e | e
  · exact ⟨m,hm,(h.nat_props hm).2 n e,fun _ a => a⟩
  · rcases h.succ.mp e with e | rfl
    · exact ⟨n,hn,fun _ a => a,(h.nat_props hn).2 m e⟩
    · exact ⟨_,hm,fun _ a => a,fun _ a => a⟩

private theorem compact_row (hi : M.E i M.N) (hm : M.E m M.N) :
    ∃ b, M.E b M.N ∧ ∀ j, M.E j m → ∀ k, M.Enc h.pairTable i j k → M.E k b := by
  let P := fun m => ∃ b, M.E b M.N ∧ ∀ j, M.E j m →
    ∀ k, M.Enc h.pairTable i j k → M.E k b
  refine h.nat_ind P (by unfold P Enc; zf_form)
    ⟨M.zero,h.ind.1,fun _ e => (h.empty e).elim⟩ ?_ hm
  rintro j hj ⟨a,ha,ih⟩
  obtain ⟨k,hk,_,u⟩ := h.pair_table_total hi hj
  obtain ⟨b,hb,ab,kb⟩ := h.compact_bound ha (h.ind.2 _ hk)
  refine ⟨b,hb,?_⟩
  intro l hl r er
  rcases h.succ.mp hl with e | rfl
  · exact ab _ (ih _ e _ er)
  · exact kb _ (h.succ.mpr (.inr (u _ er)))

theorem dyadic_window_bound (hn : M.E n M.N) (hm : M.E m M.N) :
    ∃ b, M.E b M.N ∧ ∀ i j, M.E i n → M.E j m →
      ∀ k, M.Enc h.pairTable i j k → M.E k b := by
  let P := fun n => ∃ b, M.E b M.N ∧ ∀ i j, M.E i n → M.E j m →
    ∀ k, M.Enc h.pairTable i j k → M.E k b
  refine h.nat_ind P (by unfold P Enc; zf_form)
    ⟨M.zero,h.ind.1,fun _ _ e => (h.empty e).elim⟩ ?_ hn
  rintro i hi ⟨a,ha,ih⟩
  obtain ⟨c,hc,row⟩ := h.compact_row hi hm
  obtain ⟨b,hb,ab,cb⟩ := h.compact_bound ha hc
  refine ⟨b,hb,?_⟩
  intro l j hl hj k ek
  rcases h.succ.mp hl with e | rfl
  · exact ab _ (ih _ _ e hj _ ek)
  · exact cb _ (row _ hj _ ek)

include h in
private theorem compact_equal (hf : M.E f h.tape) (hg : M.E g h.tape)
    (ef : M.App f i k) (eg : M.App g i k) (v : V) : M.App f i v ↔ M.App g i v :=
  ⟨fun e => h.app_unique (h.space_iff.mp hf) ef e ▸ eg,
   fun e => h.app_unique (h.space_iff.mp hg) eg e ▸ ef⟩

/-- A positive answer means that the prefix extended by zero is still
represented at arbitrarily late stages. Only positions below i are read. -/
private def ZeroOften (F x i : V) : Prop :=
  ∀ b, M.E b M.N → ∃ m f, M.E m M.N ∧ M.Sub b m ∧ M.App F m f ∧
    M.Same i x f ∧ M.App f i M.zero

private theorem compact_branch (F : V) :
    ∃ x, M.E x h.tape ∧ ∀ i, M.E i M.N →
      (ZeroOften (M := M) F x i ∧ M.App x i M.zero) ∨
      (¬ ZeroOften (M := M) F x i) ∧ M.App x i (M.succ M.zero) := by
  obtain ⟨H,_,eqH⟩ := h.graph h.reals M.N (ZeroOften (M := M) F)
    (by unfold ZeroOften Sub Same; zf_form)
  let Q := fun x y => M.E y h.tape ∧ ∀ i, M.E i M.N →
    (M.App H x i ∧ M.App y i M.zero) ∨ (¬ M.App H x i) ∧ M.App y i (M.succ M.zero)
  have total (x) (_ : M.E x h.reals) : ∃ y, M.E y h.reals ∧ Q x y := by
    let bit := fun i v => (M.App H x i ∧ v = M.zero) ∨
      (¬ M.App H x i) ∧ v = M.succ M.zero
    have t : ∀ i, M.E i M.N → ∃ v, M.E v M.two ∧ bit i v ∧
        ∀ w, M.E w M.two → bit i w → w = v := by
      intro i _
      by_cases e : M.App H x i
      · refine ⟨_,h.zero_bit,.inl ⟨e,rfl⟩,?_⟩
        rintro w _ (⟨_,a⟩ | ⟨bad,_⟩)
        · exact a
        · exact (bad e).elim
      · refine ⟨_,h.one_bit,.inr ⟨e,rfl⟩,?_⟩
        rintro w _ (⟨bad,_⟩ | ⟨_,a⟩)
        · exact (e bad).elim
        · exact a
    obtain ⟨y,fy,ey⟩ := h.function M.N M.two bit (by unfold bit; zf_form) t
    have hy : M.E y h.tape := h.space_iff.mpr fy
    refine ⟨y,h.tape_sub _ hy,hy,?_⟩
    intro i hi
    by_cases e : M.App H x i
    · exact .inl ⟨e,(ey _ _).mpr ⟨hi,h.zero_bit,.inl ⟨e,rfl⟩⟩⟩
    · exact .inr ⟨e,(ey _ _).mpr ⟨hi,h.one_bit,.inr ⟨e,rfl⟩⟩⟩
  have move {x y i} (hy : M.E y h.reals) (eq : M.Same i y x)
      (a : M.App H x i) : M.App H y i := by
    obtain ⟨_,hi,unbounded⟩ := (eqH _ _).mp a
    refine (eqH _ _).mpr ⟨hy,hi,?_⟩
    intro b hb
    obtain ⟨m,f,hm,bm,mf,xf,z⟩ := unbounded b hb
    exact ⟨m,f,hm,bm,mf,same_join eq xf,z⟩
  have step : ∀ {n x y z t}, M.E n M.N → M.E x h.reals → M.E y h.reals →
      M.E z h.reals → M.E t h.reals → Q x z → Q y t → M.Same n x y →
      M.Same (M.succ n) z t := by
    intro n x y z t hn hx hy _ _ a b eq i hi v
    have ni := (h.nat_props (h.ind.2 _ hn)).1 _ hi
    have cut : M.Sub i n := by
      rcases h.succ.mp hi with e | rfl
      · exact (h.nat_props hn).2 _ e
      · exact fun _ e => e
    have transfer : M.App H x i ↔ M.App H y i :=
      ⟨move hy (same_flip (same_cut eq cut)),move hx (same_cut eq cut)⟩
    rcases a.2 i ni with ⟨ax,az⟩ | ⟨ax,az⟩ <;>
      rcases b.2 i ni with ⟨by',bt⟩ | ⟨by',bt⟩
    · exact h.compact_equal a.1 b.1 az bt v
    · exact (by' (transfer.mp ax)).elim
    · exact (ax (transfer.mpr by')).elim
    · exact h.compact_equal a.1 b.1 az bt v
  obtain ⟨x,hx,xt,spec⟩ := h.delayed_fixed Q (by unfold Q; zf_form) total step
  refine ⟨x,xt,?_⟩
  intro i hi
  rcases spec i hi with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨((eqH _ _).mp a).2.2,b⟩
  · exact .inr ⟨fun e => a ((eqH _ _).mpr ⟨hx,hi,e⟩),b⟩

/-- A section need only be inhabited at each stage. No sequence selecting
a representative from every section is required. -/
theorem dyadic_compact_tape (F : V)
    (typed : ∀ m f, M.App F m f → M.E f h.tape)
    (often : ∀ m, M.E m M.N → ∃ f, M.App F m f) :
    ∃ x, M.E x h.tape ∧ ∀ n, M.E n M.N → ∀ b, M.E b M.N →
      ∃ m f, M.E m M.N ∧ M.Sub b m ∧ M.App F m f ∧ M.Same n x f := by
  obtain ⟨x,hx,step⟩ := h.compact_branch F
  let P := fun n => ∀ b, M.E b M.N →
    ∃ m f, M.E m M.N ∧ M.Sub b m ∧ M.App F m f ∧ M.Same n x f
  have base : P M.zero := by
    intro b hb
    obtain ⟨f,e⟩ := often b hb
    exact ⟨b,f,hb,fun _ h' => h',e,fun _ a => (h.empty a).elim⟩
  have advance (i) (hi : M.E i M.N) (ih : P i) : P (M.succ i) := by
    intro b hb
    have next {m f k} (mf : M.App F m f) (s : M.Same i x f)
        (xk : M.App x i k) (fk : M.App f i k) : M.Same (M.succ i) x f := by
      intro j hj v
      rcases h.succ.mp hj with e | rfl
      · exact s _ e _
      · exact h.compact_equal hx (typed _ _ mf) xk fk v
    rcases step i hi with ⟨frequent,x0⟩ | ⟨rare,x1⟩
    · obtain ⟨m,f,hm,bm,mf,s,f0⟩ := frequent b hb
      exact ⟨m,f,hm,bm,mf,next mf s x0 f0⟩
    · apply Classical.byContradiction
      intro fail
      apply rare
      intro a ha
      obtain ⟨c,hc,ac,bc⟩ := h.compact_bound ha hb
      obtain ⟨m,f,hm,cm,mf,s⟩ := ih c hc
      obtain ⟨v,hv,fv,_⟩ := (h.space_iff.mp (typed _ _ mf)).2 _ hi
      rcases h.succ.mp hv with e | rfl
      · rcases h.succ.mp e with e | rfl
        · exact (h.empty e).elim
        · exact ⟨m,f,hm,fun _ u => cm _ (ac _ u),mf,s,fv⟩
      · exact (fail ⟨m,f,hm,fun _ u => cm _ (bc _ u),mf,next mf s x1 fv⟩).elim
  exact ⟨x,hx,fun _ hn => h.nat_ind P (by unfold P Sub Same; zf_form) base advance hn⟩

/-- Internal diagonal compactness for a set-coded array of binary tapes
indexed by an arbitrary internal subset of the naturals. -/
theorem dyadic_compact (sub : M.Sub I M.N) (P : V → V → Prop)
    (fo : M.FO (fun t : V × V => P t.1 t.2))
    (often : ∀ n, M.E n M.N → ∃ z, M.E z (h.space I h.tape) ∧ P n z) :
    ∃ z, M.E z (h.space I h.tape) ∧ ∀ n, M.E n M.N →
      ∃ m w, M.E m M.N ∧ M.Sub n m ∧ M.E w (h.space I h.tape) ∧ P m w ∧
        ∀ i j, M.E i I → M.E i n → M.E j n →
          ∀ t u, M.App z i t → M.App w i u → ∀ v, M.App t j v ↔ M.App u j v := by
  obtain ⟨G,_,eG⟩ := h.graph M.N (h.space I h.tape) P fo
  obtain ⟨R,cover,eR⟩ := h.tape_cover sub
  obtain ⟨F,_,eF⟩ := h.graph M.N h.tape
    (fun m f => ∃ w, M.App G m w ∧ M.App R f w) (by zf_form)
  have total : ∀ m, M.E m M.N → ∃ f, M.App F m f := by
    intro m hm
    obtain ⟨w,hw,pw⟩ := often m hm
    obtain ⟨f,hf,rw⟩ := cover.2 _ hw
    exact ⟨f,(eF _ _).mpr ⟨hm,hf,w,(eG _ _).mpr ⟨hm,hw,pw⟩,rw⟩⟩
  obtain ⟨x,hx,late⟩ := h.dyadic_compact_tape F (fun _ _ e => ((eF _ _).mp e).2.1) total
  obtain ⟨z,hz,rz,_⟩ := cover.1.2 _ hx
  have read := ((eR _ _).mp rz).2.2
  refine ⟨z,hz,?_⟩
  intro n hn
  obtain ⟨b,hb,bound⟩ := h.dyadic_window_bound hn hn
  obtain ⟨m,f,hm,nm,mf,same⟩ := late b hb n hn
  obtain ⟨_,_,w,gw,rw⟩ := (eF _ _).mp mf
  obtain ⟨_,hw,pw⟩ := (eG _ _).mp gw
  have read' := ((eR _ _).mp rw).2.2
  refine ⟨m,w,hm,nm,hw,pw,?_⟩
  intro i j hi ni nj t u zt wu v
  obtain ⟨k,_,e,_⟩ := h.pair_table_total (sub _ hi) ((h.nat_props hn).1 _ nj)
  exact (read _ hi _ zt _ _ e v).trans
    ((same k (bound _ _ ni nj _ e) v).trans (read' _ hi _ wu _ _ e v).symm)

end IU872.ZF.Ops.Model
