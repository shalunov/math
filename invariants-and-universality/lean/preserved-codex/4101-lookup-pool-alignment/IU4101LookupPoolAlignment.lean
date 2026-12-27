import IU4101DualSuccessorPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101Cantor
open IU4101BottomWords IU4101BottomRecords IU4101DualSuccessorPlacement
open IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction Classical
noncomputable section
namespace IU4101LookupPoolAlignment
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def wordReal (w : N M) := tape (fun j => IU823FO.bool (look w j))

theorem word_real_code {w : Γ → N M} (dw : Num A w) :
    RV A (fun t => wordReal (w t)) :=
  FnV.tape (show FnV A (fun t j => IU823FO.bool (look (w t) j)) from
    (dw.up.look (Num.norm (V.last A))).bool)

theorem real_fits_word (w : N M) : IU4101Cantor.Fits (wordReal w) w := by
  intro j _
  unfold wordReal
  rw [(graph_exists (t:=fun j => IU823FO.bool (look w j)) (((Num.const w).look (Num.norm (V.root M))).bool)).bit_tape]
  by_cases h : look w j = 0 <;> simp [IU823FO.bool,h,nz]

theorem near_same_fits {x y : Real M} {w : N M}
    (hy : IU311Internal.Near M (lo w) x.v y.v) (hx : IU4101Cantor.Fits x w) :
    IU4101Cantor.Fits y w := by
  intro j jh
  have e : bit y j = bit x j := by
    unfold bit
    by_cases b : M.mem j.v x.v
    · rw [ite_eq_left b,ite_eq_left ((hy j jh).mp b)]
    · rw [ite_eq_right b,ite_eq_right (fun m => b ((hy j jh).mpr m))]
  exact e.trans (hx _ jh)

def PoolLocated (P : M.obj) (w j : N M) :=
  ∀ y, M.mem y (IU311Internal.Cantor M) →
    IU311Internal.Near M (lo w) (wordReal w).v (read M (read M P j.v) y)

theorem near_code {n : Γ → N M} {x y : Γ → M.obj}
    (dn : Num A n) (dx : V A x) (dy : V A y) :
    IU823FO.D A (fun t => IU311Internal.Near M (n t) (x t) (y t)) := by
  apply IU823FO.D.allN
  let k := Num.norm (V.last A)
  exact (k.lt dn.up).imp ((k.v.mem dx.up).iff (k.v.mem dy.up))

theorem pool_located_code {P : Γ → M.obj} {w j : Γ → N M} (dP : V A P)
    (dw : Num A w) (dj : Num A j) :
    IU823FO.D A (fun t => PoolLocated (P t) (w t) (j t)) := by
  apply IU823FO.D.all
  let y := V.last A
  exact (y.mem (V.const _)).imp (near_code dw.up.lo (word_real_code dw.up).v
    ((dP.up.rd dj.up.v).rd y))

def reserve (P : M.obj) (w lower : N M) :=
  pick 0 (TraceP.Least (fun j => lower < j ∧ PoolLocated P w j))

theorem reserve_code {P : Γ → M.obj} {w lower : Γ → N M}
    (dP : V A P) (dw : Num A w) (dl : Num A lower) :
    Num A (fun t => reserve (P t) (w t) (lower t)) := by
  unfold reserve TraceP.Least
  apply Num.pick
  let j := Num.norm (V.last A)
  exact ((dl.up.lt j).and (pool_located_code dP.up dw.up j)).and <|
    IU823FO.D.allN (let k := Num.norm (V.last A.up);
      (k.lt j.up).imp ((dl.up.up.lt k).and (pool_located_code dP.up.up dw.up.up k)).neg)

theorem reserve_actual {P K : M.obj} (raw : IU311Internal.Raw M P K) (w lower : N M) :
    lower < reserve P w lower ∧ PoolLocated P w (reserve P w lower) := by
  have exists_ : ∃ j, lower < j ∧ PoolLocated P w j := by
    obtain ⟨j,le,fit⟩ := raw.dense (wordReal w).v
      ((IU311Internal.real_iff _ _).mpr ⟨_,rfl⟩) (lo w) (S lower)
    exact ⟨j,tll (next lower) le,fit⟩
  let j := Num.norm (V.root M)
  obtain ⟨k,h⟩ := TraceP.least_exists (((Num.const lower).lt j).and
    (pool_located_code (V.const P) (Num.const w) j)) exists_
  have e : reserve P w lower = k :=
    pick_spec h (fun _ h' => anti (TraceP.Least.le h' h.1) (TraceP.Least.le h h'.1))
  exact e.symm ▸ h.1

def poolTrace (P : M.obj) := iter 0 (fun j l => reserve P (lo j) l)

def sourceLabel (P : M.obj) (m : N M) := poolTrace P (S m)

theorem source_label_code {P : Γ → M.obj} {m : Γ → N M} (dP : V A P) (dm : Num A m) :
    Num A (fun t => sourceLabel (P t) (m t)) :=
  (Num.const 0).iter (s:=fun t j l => reserve (P t) (lo j) l) dm.s (reserve_code dP.up.up
    (Num.norm (V.last A)).up.lo (Num.norm (V.last A.up)))

theorem source_label_at (P : M.obj) (m : N M) :
    sourceLabel P m = reserve P (lo m) (poolTrace P m) :=
  iter_succ _ (s:=fun j l => reserve P (lo j) l) (fun j l => reserve_code (V.const P) j.lo l) _

theorem source_located {P K : M.obj} (raw : IU311Internal.Raw M P K) (m : N M) :
    PoolLocated P (lo m) (sourceLabel P m) := by
  rw [source_label_at]
  exact (reserve_actual raw _ _).2

theorem trace_increases {P K : M.obj} (raw : IU311Internal.Raw M P K) (m : N M) :
    poolTrace P m < poolTrace P (S m) := by
  have e := (reserve_actual raw (lo m) (poolTrace P m)).1
  change poolTrace P m < sourceLabel P m
  rwa [source_label_at]

theorem source_label_strict {P K : M.obj} (raw : IU311Internal.Raw M P K) {a b : N M}
    (h : a < b) : sourceLabel P a < sourceLabel P b := by
  let p (b : N M) := a < b → sourceLabel P a < sourceLabel P b
  suffices h' : p b from h' h
  apply IU823FO.D.ind (r:=p) _ _ _ b
  · let j := Num.norm (V.root M)
    exact ((Num.const a).lt j).imp
      ((source_label_code (V.const P) (Num.const a)).lt (source_label_code (V.const P) j))
  · exact fun h => (lt0 _ h).elim
  · intro b ih h
    rcases ltS.mp h with rfl|ab
    · exact trace_increases raw _
    · exact IU823FO.trans (ih ab) (trace_increases raw _)

theorem source_label_inj {P K : M.obj} (raw : IU311Internal.Raw M P K) {a b : N M}
    (h : sourceLabel P a = sourceLabel P b) : a = b := by
  rcases IU823FO.total a b with le|lt
  · rcases IU823FO.total b a with ge|lt
    · exact anti le ge
    · exact ((ne_of_lt (source_label_strict raw lt)) h).elim
  · exact ((ne_of_lt (source_label_strict raw lt)) h.symm).elim


def Aligned (P : M.obj) :=
  IU311Internal.tab M M.omega (fun m => read M P (sourceLabel P (asN M m)).v)

theorem aligned_code {P : Γ → M.obj} (dP : V A P) : V A (fun t => Aligned (P t)) :=
  IU311Internal.vTab (V.const _) (dP.up.rd (source_label_code dP.up (Num.norm (V.last A))).v)

theorem aligned_reads (P : M.obj) :
    IU311Internal.On M M.omega (Aligned P) ∧ ∀ j : N M,
      read M (Aligned P) j.v = read M P (sourceLabel P j).v := by
  have r := IU311Internal.tab_spec M.omega
    ((V.const P).rd (source_label_code (V.const P) (Num.norm (V.root M))).v)
  refine ⟨r.1,fun j => ?_⟩
  have d := r.2 _ j.ok
  rwa [asN_v] at d

theorem near_of_same_word {x y : Real M} {w : N M}
    (hx : IU4101Cantor.Fits x w) (hy : IU4101Cantor.Fits y w) :
    IU311Internal.Near M (lo w) x.v y.v := by
  intro j jh
  exact IU821FO.bit_one.symm.trans
    ((iff_of_eq (congrArg (fun b => b = (1 : N M)) ((hx j jh).trans (hy j jh).symm))).trans IU821FO.bit_one)

theorem real_fits_node (x : Real M) (n : N M) :
    IU4101Cantor.Fits x (IU4101Dictionary.node x n) := by
  intro j h
  have jn : j < n := by simpa only [IU4101Dictionary.node,lo_tab] using h
  unfold IU4101Dictionary.node
  rw [look_tab (bitIn x) jn,bit_bool]

/-- Actual pool recataloguing by arithmetic parts. The original raw
    pool embeddings are used without changing their values; all new
    labels in part w are entirely in the true physical Cantor
    cylinder of w, including nonstandard finite widths. -/
theorem aligned_raw {P K : M.obj} (raw : IU311Internal.Raw M P K) :
    IU311Internal.Raw M (Aligned P) K ∧
      ∀ m : N M, PoolLocated (Aligned P) (lo m) m := by
  let rd := aligned_reads P
  have aligned (m : N M) : PoolLocated (Aligned P) (lo m) m := by
    intro y hy
    rw [rd.2 m]
    exact source_located raw m y hy
  refine ⟨⟨rd.1,raw.extra,fun j => (rd.2 j).symm ▸ raw.runs (sourceLabel P j),?_,?_,?_⟩,aligned⟩
  · intro i j x y hx hy h
    rw [rd.2 i,rd.2 j] at h
    exact source_label_inj raw (raw.apart _ _ _ _ hx hy h)
  · intro j x y hx hy h
    apply raw.disjoint (sourceLabel P j) x y hx hy
    rwa [rd.2 j] at h
  · intro x hx n l
    let r : Real M := ⟨x,(M.power_spec _ _).mp hx⟩
    let w := IU4101Dictionary.node r n
    let j := cp w (S l)
    have jw : lo j = w := lo_cp _ _
    have jn : lo w = n := lo_tab _ _
    have a : IU311Internal.Near M (lo w) x (wordReal w).v :=
      near_of_same_word (real_fits_node r n) (real_fits_word w)
    refine ⟨j,ll (le_of_lt (next _)) (cpR _ _),fun y hy => ?_⟩
    have b := jw ▸ aligned j y hy
    exact jn ▸ fun k hk => (a k hk).trans (b k hk)

theorem payload_fits_its_part {P K : M.obj} (raw : IU311Internal.Raw M P K)
    (m n : N M) (w : M.obj) :
    IU311Internal.Near M (lo (lo m)) (wordReal (lo m)).v (payload (Aligned P) m n w) := by
  exact (aligned_raw raw).2 m _ ((IU311Internal.real_iff _ _).mpr ⟨wordName n w,rfl⟩)

/-- Physical strengthening of the dual finite placement arm. For one fixed
    table and one fixed recatalogued family of actual disjoint pools,
    place a new nonreserved bottom record in any requested physical finite
    Cantor cylinder and realize all incident upper bits simultaneously. -/
theorem actual_bottom_placement_in_physical_cylinder (M : Model.{u}) :
    ∃ r : Real M, UpperArm r ∧
      ∀ (P K z i D : M.obj) (rank w physical lower : N M), IU311Internal.Raw M P K →
      (∀ j k : N M, j < lo w → k < lo w → j ≠ k →
        packedRecord z i D (upperRecord w j) ≠ packedRecord z i D (upperRecord w k)) →
      ∃ n m : N M, lower < m ∧ n ≠ 0 ∧
        PrintedRecord (Aligned P) z D (outputAt (Aligned P) z D (lowerCandidate n m)) ∧
        IU311Internal.Near M (lo physical) (wordReal physical).v
          (outputAt (Aligned P) z D (lowerCandidate n m)) ∧
        (∀ reserved : N M, outputAt (Aligned P) z D (lowerCandidate n m) ≠
          payload (Aligned P) reserved 0 M.empty) ∧
        ∀ j : N M, j < lo w →
          bit r (edgeIndex z i D rank (lowerCandidate n m) (upperRecord w j)) =
            IU823FO.bool (hi (look w j)) := by
  obtain ⟨r,up,down⟩ := actual_shared_two_sort_placement M
  refine ⟨r,up,fun P K z i D rank w physical lower raw distinct => ?_⟩
  obtain ⟨n,m,mp,ml,nn,bits⟩ := down z i D rank w physical lower distinct
  have loc := payload_fits_its_part raw m (lo (prefixWord n)) (wordAt z D (prefixWord n))
  have loc' : IU311Internal.Near M (lo physical) (wordReal physical).v
      (outputAt (Aligned P) z D (lowerCandidate n m)) := by
    simpa only [mp,outputAt,lowerCandidate,lo_cp,hi_cp] using loc
  exact ⟨n,m,ml,nn,lower_candidate_record _ _ _ _ _,loc',
    fun reserved => lower_candidate_not_reserved (aligned_raw raw).1 z D n m reserved nn,bits⟩

end IU4101LookupPoolAlignment
