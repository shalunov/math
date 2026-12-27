import IU4101TwoSortPhysical

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101Cantor
open IU4101BottomWords IU4101BottomRecords IU4101FirstSuccessorRecords
open IU4101FirstSuccessorPlacement IU4101DualSuccessorPlacement IU4101LookupPoolAlignment
open IU4101TwoSortPhysical IU4101FirstSuccessorRestriction Classical
noncomputable section
namespace IU4101TwoSortStage
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500

def snocFn (L t : N M) (i : N M) := if i < lo L then look L i else t

theorem snoc_fn_code {L t : Γ → N M} (dl : Num A L) (dt : Num A t) :
    FnV A (fun x => snocFn (L x) (t x)) :=
  let i := Num.norm (V.last A)
  Num.cond (i.lt dl.up.lo) (dl.up.look i) dt.up

def snoc (L t : N M) := tab (S (lo L)) (snocFn L t)

theorem snoc_code {L t : Γ → N M} (dl : Num A L) (dt : Num A t) :
    Num A (fun x => snoc (L x) (t x)) := dl.lo.s.tab (snoc_fn_code dl dt)

theorem snoc_len (L t : N M) : lo (snoc L t) = S (lo L) := lo_tab _ _

private theorem snoc_inside (L t : N M) : Inside (snocFn L t) := by
  let j := Num.norm (V.root M)
  exact graph_exists (Num.cond (j.lt ((Num.const L).lo)) ((Num.const L).look j) (Num.const t))

theorem snoc_read_old (L t : N M) {j : N M} (h : j < lo L) :
    look (snoc L t) j = look L j := by
  unfold snoc
  rw [look_tab (snoc_inside L t)
    (IU823FO.trans h (next _)),snocFn,ite_eq_left h]

theorem snoc_read_last (L t : N M) : look (snoc L t) (lo L) = t := by
  unfold snoc
  rw [look_tab (snoc_inside L t)
    (next _),snocFn,ite_eq_right (fun he => (ne_of_lt he) rfl)]

def LabelCap (L : N M) := stack (fun j => lo (look L j)) (lo L)

theorem label_bounded {L j : N M} (h : j < lo L) : lo (look L j) ≤ LabelCap L :=
  IU4101LookupBank.stack_traces_bound (f:=fun j => lo (look L j))
    (graph_exists (((Num.const L).look (Num.norm (V.root M))).lo)) h

def requestBit (Z : M.obj) (j k : N M) : N M :=
  if M.mem k.v (read M Z j.v) then 1 else 0

theorem request_bit_code {Z : Γ → M.obj} {j k : Γ → N M}
    (dz : V A Z) (dj : Num A j) (dk : Num A k) :
    Num A (fun x => requestBit (Z x) (j x) (k x)) :=
  Num.cond (dk.v.mem (dz.rd dj.v)) (Num.const 1) (Num.const 0)

theorem request_bit_bool (Z : M.obj) (j k : N M) :
    IU823FO.bool (requestBit Z j k) = requestBit Z j k := by
  unfold requestBit
  split <;> simp [IU823FO.bool,nz]

def lowerDemand (Z : M.obj) (U k : N M) :=
  tab (lo U) (fun j => cp (look U j) (requestBit Z j k))

def upperDemand (Z : M.obj) (L j : N M) :=
  tab (lo L) (fun k => cp (look L k) (requestBit Z j k))

theorem lower_demand_read (Z : M.obj) (U k : N M) {j : N M} (h : j < lo U) :
    look (lowerDemand Z U k) j = cp (look U j) (requestBit Z j k) := by
  unfold lowerDemand
  exact look_tab (graph_exists
    (((Num.const U).look (Num.norm (V.root M))).cp
      (request_bit_code (V.const Z) (Num.norm (V.root M)) (Num.const k)))) h

theorem upper_demand_read (Z : M.obj) (L j : N M) {k : N M} (h : k < lo L) :
    look (upperDemand Z L j) k = cp (look L k) (requestBit Z j k) := by
  unfold upperDemand
  exact look_tab (graph_exists
    (((Num.const L).look (Num.norm (V.root M))).cp
      (request_bit_code (V.const Z) (Num.const j) (Num.norm (V.root M))))) h

/-- Both physical frontiers are actual coded finite initial lists. The finite
    edge rectangle, lower physical prefixes, and semantic injectivity all
    belong to one unchanged table and the original output records. -/
structure Matches (p z s x Y Z : M.obj) (rank width : N M) (table : Real M) (L U : N M) : Prop where
  lower_diff : ∀ j k : N M, j < lo L → k < lo L → j ≠ k →
    outputAt p z x (look L j) ≠ outputAt p z x (look L k)
  upper_diff : ∀ j k : N M, j < lo U → k < lo U → j ≠ k →
    packedRecord z s x (look U j) ≠ packedRecord z s x (look U k)
  upper_valid : ∀ j : N M, j < lo U → Valid z s x (look U j)
  lower_near : ∀ j : N M, j < lo L →
    IU311Internal.Near M width (read M Y j.v) (outputAt p z x (look L j))
  edge : ∀ (j k : N M), j < lo U → k < lo L →
    bit table (edgeIndex z s x rank (look L k) (look U j)) = requestBit Z j k

private theorem still_distinct (L t : N M) {f : N M → M.obj}
    (prior : ∀ j k : N M, j < lo L → k < lo L → j ≠ k → f (look L j) ≠ f (look L k))
    (fresh : ∀ j : N M, j < lo L → f (look L j) ≠ f t) :
    ∀ j k : N M, j < lo (snoc L t) → k < lo (snoc L t) → j ≠ k →
      f (look (snoc L t) j) ≠ f (look (snoc L t) k) := by
  intro j k hj hk ne
  rw [snoc_len] at hj hk
  rcases ltS.mp hj with rfl|hj <;> rcases ltS.mp hk with rfl|hk
  · exact (ne rfl).elim
  · rw [snoc_read_last,snoc_read_old L t hk]
    exact (fresh k hk).symm
  · rw [snoc_read_old L t hj,snoc_read_last]
    exact fresh j hj
  · rw [snoc_read_old L t hj,snoc_read_old L t hk]
    exact prior j k hj hk ne

/-- One lower step on the fixed table keeps the entire old frontier, installs
    the next actual cylinder of the physical board, and realizes all edges
    to the already assigned upper frontier, with a fresh nonreserved record. -/
theorem extend_lower {P K z s x Y Z : M.obj} {rank width L U : N M} {table : Real M}
    (raw : IU311Internal.Raw M P K) (arm : LowerArm table)
    (realY : M.mem (read M Y (lo L).v) (IU311Internal.Cantor M))
    (old : Matches (Aligned P) z s x Y Z rank width table L U) :
    ∃ t : N M, lo (hi t) ≠ 0 ∧
      Matches (Aligned P) z s x Y Z rank width table (snoc L t) U := by
  let y : Real M := ⟨read M Y (lo L).v,(M.power_spec _ _).mp realY⟩
  let w := IU4101Dictionary.node y width
  let f := lowerDemand Z U (lo L)
  have was : lo f = lo U := lo_tab _ _
  have sep : ∀ j k : N M, j < lo f → k < lo f → j ≠ k →
      packedRecord z s x (upperRecord f j) ≠ packedRecord z s x (upperRecord f k) := by
    intro j k jh kh ne
    rw [upperRecord,upperRecord,lower_demand_read Z U _ (was ▸ jh),
      lower_demand_read Z U _ (was ▸ kh),lo_cp,lo_cp]
    exact old.upper_diff j k (was ▸ jh) (was ▸ kh) ne
  obtain ⟨n,m,mp,gt,nn,edge⟩ := arm z s x rank f w (LabelCap L) sep
  let t := lowerCandidate n m
  have dst := (aligned_raw raw).1
  have tl : lo t = m := lo_cp _ _
  have tw : lo (hi t) = n := by simp [t,lowerCandidate,prefixWord,lo_tab]
  have fresh (j : N M) (jh : j < lo L) :
      outputAt (Aligned P) z x (look L j) ≠ outputAt (Aligned P) z x t := by
    intro eq
    have same := (payload_readback dst (word_at_is_word z x (hi (look L j))).1
      (word_at_is_word z x (hi t)).1 eq).1
    exact (ne_of_lt (llt (label_bounded jh) gt) : _ ≠ _) (same.trans tl)
  have len : lo w = width := lo_tab _ _
  have near : IU311Internal.Near M width y.v (outputAt (Aligned P) z x t) := by
    have wu := near_of_same_word (real_fits_node y width) (real_fits_word w)
    have xy := payload_fits_its_part raw m (lo (hi t)) (wordAt z x (hi t))
    change IU311Internal.Near M (lo (lo m)) (wordReal (lo m)).v
      (payload (Aligned P) m (lo (hi t)) (wordAt z x (hi t))) at xy
    rw [mp] at xy
    exact len ▸ fun j jh => (wu j jh).trans (by simpa only [outputAt,tl] using xy j jh)
  refine ⟨t,tw.symm ▸ nn,⟨still_distinct L t old.lower_diff fresh,
    old.upper_diff,old.upper_valid,?_,?_⟩⟩
  · intro j jh
    rw [snoc_len] at jh
    rcases ltS.mp jh with rfl|lt
    · rw [snoc_read_last]
      exact near
    · rw [snoc_read_old L t lt]
      exact old.lower_near j lt
  · intro j k jh kh
    rw [snoc_len] at kh
    rcases ltS.mp kh with rfl|lt
    · rw [snoc_read_last]
      have e := edge j (was.symm ▸ jh)
      rwa [upperRecord,lower_demand_read Z U _ jh,lo_cp,hi_cp,request_bit_bool] at e
    · rw [snoc_read_old L t lt]
      exact old.edge j k jh lt

/-- One upper step uses the same table and physical record meanings. It adds
    a fresh valid upper record without changing any assigned lower value. -/
theorem extend_upper {p K z s x Y Z : M.obj} {rank width L U : N M} {table : Real M}
    (raw : IU311Internal.Raw M p K) (arm : UpperArm table)
    (old : Matches p z s x Y Z rank width table L U) :
    ∃ t : N M, Matches p z s x Y Z rank width table L (snoc U t) := by
  let f := upperDemand Z L (lo U)
  have was : lo f = lo L := lo_tab _ _
  have sep : ∀ j k : N M, j < lo f → k < lo f → j ≠ k →
      outputAt p z x (lowerRecord f j) ≠ outputAt p z x (lowerRecord f k) := by
    intro j k jh kh ne
    rw [lowerRecord,lowerRecord,upper_demand_read Z L _ (was ▸ jh),
      upper_demand_read Z L _ (was ▸ kh),lo_cp,lo_cp]
    exact old.lower_diff j k (was ▸ jh) (was ▸ kh) ne
  obtain ⟨m,_,gt,valid,edge⟩ := arm z s x p K rank f 0 (LabelCap U) raw sep
  let t := candidate f m
  have fresh (j : N M) (jh : j < lo U) :
      packedRecord z s x (look U j) ≠ packedRecord z s x t := by
    intro eq
    have eq := (op_inj eq).1
    have a : lo t = m := lo_cp _ _
    exact (ne_of_lt (llt (label_bounded jh) gt)) (N.ext (eq.trans (congrArg N.v a)))
  refine ⟨t,⟨old.lower_diff,still_distinct U t old.upper_diff fresh,?_,old.lower_near,?_⟩⟩
  · intro j jh
    rw [snoc_len] at jh
    rcases ltS.mp jh with rfl|lt
    · rw [snoc_read_last]
      exact valid
    · rw [snoc_read_old U t lt]
      exact old.upper_valid j lt
  · intro j k jh kh
    rw [snoc_len] at jh
    rcases ltS.mp jh with rfl|lt
    · rw [snoc_read_last]
      have e := edge k (was.symm ▸ kh)
      rwa [lowerRecord,upper_demand_read Z L _ kh,lo_cp,hi_cp,request_bit_bool] at e
    · rw [snoc_read_old U t lt]
      exact old.edge j k lt kh

theorem empty_matches (p z s x Y Z : M.obj) (rank width : N M) (table : Real M) :
    Matches p z s x Y Z rank width table (blankCode M) (blankCode M) := by
  have no (j : N M) (h : j < lo (blankCode M)) : False := by
    exact lt0 j (by simpa only [blankCode,lo_tab] using h)
  exact ⟨fun j _ h _ _ => (no j h).elim,fun j _ h _ _ => (no j h).elim,
    fun j h => (no j h).elim,fun j h => (no j h).elim,fun j _ h _ => (no j h).elim⟩

/-- The finite matching is an actual internal formula, so numerical
    minimization and induction apply to its literal checks. -/
theorem matches_code {p z s x Y Z : Γ → M.obj} {rank width L U : Γ → N M} {table : Γ → Real M}
    (dp : V A p) (dz : V A z) (ds : V A s) (dx : V A x) (dy : V A Y) (dZ : V A Z)
    (dr : Num A rank) (dn : Num A width) (dt : RV A table)
    (dl : Num A L) (du : Num A U) :
    IU823FO.D A (fun a => Matches (p a) (z a) (s a) (x a) (Y a) (Z a)
      (rank a) (width a) (table a) (L a) (U a)) := by
  let c (a : Γ) := Matches (p a) (z a) (s a) (x a) (Y a) (Z a)
      (rank a) (width a) (table a) (L a) (U a)
  let p₁ (a : Γ) := ∀ j k : N M, j < lo (L a) → k < lo (L a) → j ≠ k →
    outputAt (p a) (z a) (x a) (look (L a) j) ≠ outputAt (p a) (z a) (x a) (look (L a) k)
  let p₂ (a : Γ) := ∀ j k : N M, j < lo (U a) → k < lo (U a) → j ≠ k →
    packedRecord (z a) (s a) (x a) (look (U a) j) ≠ packedRecord (z a) (s a) (x a) (look (U a) k)
  let p₃ (a : Γ) := ∀ j : N M, j < lo (U a) → Valid (z a) (s a) (x a) (look (U a) j)
  let p₄ (a : Γ) := ∀ j : N M, j < lo (L a) →
    IU311Internal.Near M (width a) (read M (Y a) j.v) (outputAt (p a) (z a) (x a) (look (L a) j))
  let p₅ (a : Γ) := ∀ j k : N M, j < lo (U a) → k < lo (L a) →
    bit (table a) (edgeIndex (z a) (s a) (x a) (rank a) (look (L a) k) (look (U a) j)) =
      requestBit (Z a) j k
  have d₁ : IU823FO.D A p₁ := by
    apply IU823FO.D.allN
    apply IU823FO.D.allN
    let j := (Num.norm (V.last A)).up
    let k := Num.norm (V.last A.up)
    let fj := output_at_code dp.up.up dz.up.up dx.up.up (dl.up.up.look j)
    let fk := output_at_code dp.up.up dz.up.up dx.up.up (dl.up.up.look k)
    exact (j.lt dl.up.up.lo).imp ((k.lt dl.up.up.lo).imp ((j.eq k).neg.imp (fj.eq fk).neg))
  have d₂ : IU823FO.D A p₂ := by
    apply IU823FO.D.allN
    apply IU823FO.D.allN
    let j := (Num.norm (V.last A)).up
    let k := Num.norm (V.last A.up)
    let fj := packed_record_code dz.up.up ds.up.up dx.up.up (du.up.up.look j)
    let fk := packed_record_code dz.up.up ds.up.up dx.up.up (du.up.up.look k)
    exact (j.lt du.up.up.lo).imp ((k.lt du.up.up.lo).imp ((j.eq k).neg.imp (fj.eq fk).neg))
  have d₃ : IU823FO.D A p₃ := by
    apply IU823FO.D.allN
    let j := Num.norm (V.last A)
    let r := du.up.look j
    exact (j.lt du.up.lo).imp (key_distinct_code r.hi.hi.lo
      (triple_word_code dz.up ds.up dx.up r.hi.hi))
  have d₄ : IU823FO.D A p₄ := by
    apply IU823FO.D.allN
    refine ((Num.norm (V.last A)).lt dl.up.lo).imp ?_
    unfold IU311Internal.Near
    apply IU823FO.D.allN
    let j := (Num.norm (V.last A)).up
    let k := Num.norm (V.last A.up)
    exact (k.lt dn.up.up).imp ((k.v.mem (dy.up.up.rd j.v)).iff
      (k.v.mem (output_at_code dp.up.up dz.up.up dx.up.up (dl.up.up.look j))))
  have d₅ : IU823FO.D A p₅ := by
    apply IU823FO.D.allN
    apply IU823FO.D.allN
    let j := (Num.norm (V.last A)).up
    let k := Num.norm (V.last A.up)
    exact (j.lt du.up.up.lo).imp ((k.lt dl.up.up.lo).imp
      ((dt.up.up.bit.call (edge_index_code dz.up.up ds.up.up dx.up.up dr.up.up
        (dl.up.up.look k) (du.up.up.look j))).eq (request_bit_code dZ.up.up j k)))
  exact (d₁.and (d₂.and (d₃.and (d₄.and d₅)))).congr (fun a => by
    change (p₁ a ∧ p₂ a ∧ p₃ a ∧ p₄ a ∧ p₅ a) ↔ c a
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
      fun h => ⟨h.lower_diff,h.upper_diff,h.upper_valid,h.lower_near,h.edge⟩⟩)

def Initial (L L' : N M) :=
  lo L ≤ lo L' ∧ ∀ i : N M, i < lo L → look L' i = look L i

theorem initial_refl (L : N M) : Initial L L := ⟨.inl rfl,fun _ _ => rfl⟩

theorem initial_trans {L L' L'' : N M} (a : Initial L L') (b : Initial L' L'') :
    Initial L L'' := ⟨ll a.1 b.1,fun i hi => (b.2 i (tll hi a.1)).trans (a.2 i hi)⟩

theorem initial_snoc (L x : N M) : Initial L (snoc L x) :=
  ⟨snoc_len L x ▸ le_of_lt (next _),fun _ hi => snoc_read_old L x hi⟩

theorem initial_code {L L' : Γ → N M} (dl : Num A L) (du : Num A L') :
    IU823FO.D A (fun t => Initial (L t) (L' t)) := by
  refine (dl.lo.le du.lo).and ?_
  apply IU823FO.D.allN
  let j := Num.norm (V.last A)
  exact (j.lt dl.up.lo).imp ((du.up.look j).eq (dl.up.look j))

private theorem succ_bounded {a b : N M} (h : a < b) : S a ≤ b := by
  apply IU823FO.D.ind (r:=fun b => a < b → S a ≤ b) _ _ _ b h
  · let b := Num.norm (V.root M)
    exact ((Num.const a).lt b).imp (((Num.const a).s).le b)
  · exact fun h => (lt0 _ h).elim
  · intro n ih h
    rcases ltS.mp h with rfl|lt
    · exact .inl rfl
    · exact ll (ih lt) (le_of_lt (next _))

private theorem length_step {n L t : N M} (le : n ≤ lo L) : S n ≤ lo (snoc L t) := by
  rw [snoc_len]
  exact succ_bounded (ltS.mpr le)

/-- Finite rectangular realization over one immutable physical board
    prototype, from any already legal injected pair of frontiers.
    This uses *internal* induction and works at every model-natural
    cutoff, not just the external standard finite initial segments. -/
theorem fill_rectangle {P K z s x Y Z : M.obj} {rank width L U : N M} {table : Real M}
    (raw : IU311Internal.Raw M P K) (upper : UpperArm table) (lower : LowerArm table)
    (realY : ∀ j : N M, M.mem (read M Y j.v) (IU311Internal.Cantor M))
    (old : Matches (Aligned P) z s x Y Z rank width table L U) (n : N M) :
    ∃ L' U' : N M, Initial L L' ∧ Initial U U' ∧ n ≤ lo L' ∧ n ≤ lo U' ∧
      Matches (Aligned P) z s x Y Z rank width table L' U' := by
  apply IU823FO.D.ind (r:=fun n => ∃ L' U' : N M, Initial L L' ∧ Initial U U' ∧
      n ≤ lo L' ∧ n ≤ lo U' ∧ Matches (Aligned P) z s x Y Z rank width table L' U') _ _ _ n
  · apply IU823FO.D.exN
    apply IU823FO.D.exN
    let n := (Num.norm (V.root M)).up.up
    let l := (Num.norm (V.last (base M))).up
    let u := Num.norm (V.last (base M).up)
    exact (initial_code (Num.const L) l).and ((initial_code (Num.const U) u).and
      ((n.le l.lo).and ((n.le u.lo).and (matches_code (V.const (Aligned P)) (V.const z)
        (V.const s) (V.const x) (V.const Y) (V.const Z) (Num.const rank)
        (Num.const width) (RV.const table) l u))))
  · exact ⟨L,U,initial_refl L,initial_refl U,zle _,zle _,old⟩
  · rintro n ⟨l,u,hl,hu,nl,nu,st⟩
    obtain ⟨a,_,next₀⟩ := extend_lower raw lower (realY (lo l)) st
    obtain ⟨b,next₁⟩ := extend_upper (aligned_raw raw).1 upper next₀
    exact ⟨snoc l a,snoc u b,initial_trans hl (initial_snoc l a),
      initial_trans hu (initial_snoc u b),length_step nl,length_step nu,next₁⟩

end IU4101TwoSortStage
