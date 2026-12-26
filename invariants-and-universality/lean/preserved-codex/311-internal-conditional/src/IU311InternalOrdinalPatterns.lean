import IU311InternalShapeCode

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200

def patternColumns (M : Model.{u}) (q : N M) := decodeShapeFamily M (lo q) (hi q)
def patternDomain (M : Model.{u}) (q : N M) := streamSlots M (patternColumns M q)
def patternLayout (M : Model.{u}) (q : N M) := streamLayout M (patternColumns M q)
def patternNumber (M : Model.{u}) (q : N M) := canonicalNumber M (lo q) (patternColumns M q)

def patternDomains (M : Model.{u}) :=
  tab M M.omega fun q => patternDomain M (asN M q)
def patternNumbers (M : Model.{u}) :=
  tab M M.omega fun q => patternNumber M (asN M q)

variable {Γ : Type u} {A : Ctx M Γ} {q : Γ → N M}
theorem vPatternColumns (hq : Num A q) : V A (fun t => patternColumns M (q t)) :=
  vDecodeShapeFamily hq.lo hq.hi
theorem vPatternDomain (hq : Num A q) : V A (fun t => patternDomain M (q t)) :=
  vStreamSlotsAll (vPatternColumns hq)
theorem vPatternLayout (hq : Num A q) : V A (fun t => patternLayout M (q t)) :=
  vStreamLayoutAll (vPatternColumns hq)
theorem vPatternNumber (hq : Num A q) : V A (fun t => patternNumber M (q t)) :=
  vCanonicalNumber hq.lo (vPatternColumns hq)

theorem patternDomains_read (q : N M) : read M (patternDomains M) q.v = patternDomain M q := by
  have e := (tab_spec M.omega (vPatternDomain (Num.norm (V.root M)))).2 _ q.ok
  rwa [asN_v] at e
theorem patternNumbers_read (q : N M) : read M (patternNumbers M) q.v = patternNumber M q := by
  have e := (tab_spec M.omega (vPatternNumber (Num.norm (V.root M)))).2 _ q.ok
  rwa [asN_v] at e

theorem pattern_numbered (q : N M) :
    Injects M (patternDomain M q) (patternNumber M q) ∧
    ∀ i, M.mem i (patternDomain M q) → M.mem (read M (patternNumber M q) i) M.omega :=
  (canonicalNumber_spec (fun c h => ((decodeShapeFamily_iff (lo q) (hi q) c).mp h).1)).2

theorem pattern_rich (q : N M) : Rich M (patternDomain M q) (patternLayout M q) :=
  streamLayout_rich (patternColumns M q)

theorem pattern_real_shape {n : N M} {t : M.obj} :
    ∃ q : N M, lo q = n ∧ patternColumns M q = shapeRoster M n.v t := by
  obtain ⟨w,h⟩ := encode_actual_shape t (n:=n)
  exact ⟨cp n w,lo_cp _ _,by unfold patternColumns; rw [lo_cp,hi_cp,h]⟩

theorem pattern_occupied {n : N M} {q : N M} {t : M.obj}
    (he : patternColumns M q = shapeRoster M n.v t) :
    Occupied M n.v t (patternDomain M q) (patternLayout M q) := by
  intro i hi
  obtain ⟨c,k,hc,hk,rfl⟩ := (streamSlots_exact _ _).mp hi
  change Shape M n.v t (read M (streamLayout M (patternColumns M q)) (M.ordered c k)) ∧
    read M (streamLayout M (patternColumns M q)) (M.ordered c k) ≠ M.empty
  rw [streamLayout_read _ _ _ hc hk]
  exact (shapeRoster_exact _ _ _).mp (he ▸ hc)

theorem pattern_covers {n : N M} {q : N M} {t : M.obj}
    (he : patternColumns M q = shapeRoster M n.v t) {c : M.obj}
    (hc : Shape M n.v t c) (hne : c ≠ M.empty) :
    ∃ i, M.mem i (patternDomain M q) ∧ read M (patternLayout M q) i = c := by
  have cm : M.mem c (patternColumns M q) := he.symm ▸ (shapeRoster_exact _ _ _).mpr ⟨hc,hne⟩
  let z := (0 : N M)
  exact ⟨M.ordered c z.v,(streamSlots_exact _ _).mpr ⟨c,z.v,cm,z.ok,rfl⟩,
    streamLayout_read _ _ _ cm z.ok⟩

def ordPatternTarget (M : Model.{u}) (I ar Ops : M.obj) (q : N M) (x : M.obj) :=
  ∀ j, M.mem j I → read M ar j = (lo q).v →
    ∃ o, GenericReply M (patternDomain M q) (lo q).v (read M Ops j) (patternLayout M q) o ∧
      observed M (lo q).v (read M Ops j) (patternDomain M q) (patternLayout M q) x = o

theorem dOrdPatternTarget {I ar Ops : M.obj} {x : Γ → M.obj} (hq : Num A q) (hx : V A x) :
    D A (fun s => ordPatternTarget M I ar Ops (q s) (x s)) := by
  unfold ordPatternTarget
  apply D.all
  apply D.imp ((V.last A).mem (V.const I))
  apply D.imp (((V.const ar).rd (V.last A)).eq hq.up.lo.v)
  apply D.ex
  let n := hq.up.up.lo.v
  let Op := (V.const Ops).rd (V.last A).up
  let dom := vPatternDomain hq.up.up
  let loc := vPatternLayout hq.up.up
  exact (dGenericReply dom n Op loc (V.last A.up)).and
    ((vObserved n Op dom loc hx.up.up).eq (V.last A.up))

theorem ordinal_pattern_residual {I ar H : M.obj} (ad : AD M) (fam : Family M I ar H M.Ordinal) (q : N M) :
    Residual M (patternDomain M q) M.empty (ordPatternTarget M I ar H q) := by
  let d := patternDomain M q
  let u := patternLayout M q
  let n := (lo q).v
  let Z := tab M (Inputs M n) (fun _ => M.empty)
  have zspec := tab_spec (Inputs M n) (V.const M.empty)
  let ns := tab M I (fun _ => n)
  let os := tab M I (fun j => if read M ar j = n then read M H j else Z)
  let ls := tab M I (fun _ => u)
  have na := tab_spec I (V.const n)
  have la := tab_spec I (V.const u)
  have oa := tab_spec I (f:=fun j => if read M ar j = n then read M H j else Z)
    (V.ite (((V.const ar).rd (V.root M)).eq (V.const n)) ((V.const H).rd (V.root M)) (V.const Z))
  have vr (i : M.obj) (hi : M.mem i I) : Rich M d (read M ls i) := by
    rw [la.2 i hi]
    exact pattern_rich q
  have vo (i : M.obj) (hi : M.mem i I) : ∀ t, Input M (read M ns i) t →
      M.Ordinal (read M (read M os i) t) := by
    rw [na.2 i hi,oa.2 i hi]
    intro t ht
    split
    · rename_i a
      apply (fam.2.2.2 i hi).2.2 t
      rwa [a]
    · rw [zspec.2 _ ((mem_inputs _ _).mpr ht)]
      exact empty_is_ordinal M
  obtain ⟨out,_,oo,rr⟩ := simultaneous_ordinal_on_board ad (pattern_numbered q).1
    (pattern_numbered q).2 fam.1 vr vo
  refine rr.mono fun _x _hx ex j hj shape => ?_
  have read_back (y : M.obj)
      (e : observed M (read M ns j) (read M os j) d (read M ls j) y = read M out j) :
      observed M n (read M H j) d u y = read M out j := by
    rw [na.2 j hj,la.2 j hj,oa.2 j hj,ite_eq_left shape] at e
    exact e
  exact ⟨read M out j,⟨oo j hj,rr.mono fun y _ r => read_back y (r j hj)⟩,
    read_back _ (ex j hj)⟩

end IU311Internal

#print axioms IU311Internal.ordinal_pattern_residual
