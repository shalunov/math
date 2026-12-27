import IU4101BottomBoard

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift Classical
noncomputable section
namespace IU4101BottomWords
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500

def Word (n : N M) (w : M.obj) := IU311Internal.ArrayOn M n.v w

def digit (n : N M) (w : M.obj) (k : N M) :=
  if lo k = 0 then (if hi k = n then 1 else 0)
  else if pred (lo k) < n then bit (view M (read M w (pred (lo k)).v)) (hi k)
  else 0

/-- Unary length marker, followed by one interleaved Cantor lane per
    actual letter. No choice of first occurrence enters the code. -/
def wordName (n : N M) (w : M.obj) := tape (digit n w)

theorem digit_code {n : Γ → N M} {w : Γ → M.obj} {k : Γ → N M}
    (dn : Num A n) (dw : V A w) (dk : Num A k) :
    Num A (fun t => digit (n t) (w t) (k t)) :=
  Num.cond (dk.lo.eq (Num.const 0))
    (Num.cond (dk.hi.eq dn) (Num.const 1) (Num.const 0))
    (Num.cond (dk.lo.pred.lt dn) ((RV.view (dw.rd dk.lo.pred.v)).bit.call dk.hi) (Num.const 0))

theorem word_name_code {n : Γ → N M} {w : Γ → M.obj} (dn : Num A n) (dw : V A w) :
    RV A (fun t => wordName (n t) (w t)) :=
  (show FnV A (fun t => digit (n t) (w t)) from
    digit_code dn.up dw.up (Num.norm (V.last A))).tape

private theorem digit_inside (n : N M) (w : M.obj) : Inside (digit n w) :=
  graph_exists (digit_code (Num.const n) (V.const w) (Num.norm (V.root M)))

theorem name_bit (n : N M) (w : M.obj) (k : N M) :
    bit (wordName n w) k = digit n w k := by
  unfold wordName
  rw [(digit_inside n w).bit_tape]
  unfold digit
  split
  · split
    · simp [IU823FO.bool,nz]
    · simp [IU823FO.bool]
  · split
    · exact bit_bool _ _
    · simp [IU823FO.bool]

theorem name_length (n : N M) (w : M.obj) (k : N M) :
    bit (wordName n w) (cp 0 k) = (if k = n then 1 else 0) := by
  simp [name_bit,digit,lo_cp,hi_cp]

theorem name_letter (n : N M) (w : M.obj) (i j : N M) (h : i < n) :
    bit (wordName n w) (cp (S i) j) = bit (view M (read M w i.v)) j := by
  simp [name_bit,digit,lo_cp,hi_cp,sn,h]

theorem readback {n m : N M} {u v : M.obj} (lu : Word n u) (lv : Word m v)
    (he : wordName n u = wordName m v) : n = m ∧ u = v := by
  have eq : n = m := by
    apply Classical.byContradiction
    intro ne
    have eq := congrArg (fun r => bit r (cp 0 n)) he
    rw [name_length,name_length,ite_eq_left rfl,ite_eq_right ne] at eq
    exact nz eq
  subst m
  refine ⟨rfl, IU311Internal.On.ext lu.1 lv.1 (fun i hi => ?_)⟩
  let k : N M := ⟨i,IU311Internal.bounded_nat n i hi⟩
  have hkn : k < n := hi
  have hx := lu.2 i hi
  have hy := lv.2 i hi
  obtain ⟨a,ha⟩ := (IU311Internal.real_iff _ _).mp hx
  obtain ⟨b,hb⟩ := (IU311Internal.real_iff _ _).mp hy
  have bits (j : N M) : bit a j = bit b j := by
    have e := congrArg (fun r => bit r (cp (S k) j)) he
    rw [name_letter _ _ _ _ hkn,name_letter _ _ _ _ hkn] at e
    change bit (view M (read M u i)) j = bit (view M (read M v i)) j at e
    rwa [ha,hb,view_eq,view_eq] at e
  rw [ha,hb]
  apply M.ext
  intro j
  refine ⟨fun h => ?_,fun h => ?_⟩
  · let t : N M := ⟨j,a.sub _ h⟩
    apply (IU821FO.bit_one (i:=t)).mp
    rw [← bits t]
    exact (IU821FO.bit_one (i:=t)).mpr h
  · let t : N M := ⟨j,b.sub _ h⟩
    apply (IU821FO.bit_one (i:=t)).mp
    rw [bits t]
    exact (IU821FO.bit_one (i:=t)).mpr h

theorem word_name_continuous (n : N M) (u v : M.obj) (s : N M)
    (close : ∀ i : N M, i < n → IU821FO.Agree
      (view M (read M u i.v)) (view M (read M v i.v)) s) :
    IU821FO.Agree (wordName n u) (wordName n v) s := by
  intro k hk
  rw [name_bit,name_bit]
  unfold digit
  split
  · rfl
  · split
    · rename_i h
      have hi : hi k ≤ k := by
        have h := cpR (lo k) (hi k)
        rwa [IU4101DenseMixed.pair_split] at h
      exact close _ h _ (llt hi hk)
    · rfl

/-- A dedicated cylinder separates the dummy from the actual alphabet;
    real names are preserved inside the actual-letter cylinder. -/
def dummy (M : Model.{u}) : Real M :=
  IU311Internal.prependReal (IU311Internal.prefixTag 0) (tape (fun _ => (0 : N M)))

def letter (r : Real M) :=
  IU311Internal.prependReal (IU311Internal.prefixTag 1) r

theorem dummy_ne_letter (r : Real M) : dummy M ≠ letter r := by
  intro eq
  have a : IU821FO.InCyl (dummy M) (IU311Internal.prefixTag 0) :=
    IU311Internal.prepend_in_cyl _ _
  have b : IU821FO.InCyl (letter r) (IU311Internal.prefixTag 1) :=
    IU311Internal.prepend_in_cyl _ _
  rw [eq] at a
  exact IU311Internal.prefixTag_disjoint (nz (M:=M)).symm a b

theorem letter_readback {r s : Real M} (h : letter r = letter s) : r = s :=
  IU311Internal.prepend_injective _ h

theorem letter_continuous {r s : Real M} {n : N M} (h : IU821FO.Agree r s n) :
    IU821FO.Agree (letter r) (letter s) n :=
  (IU311Internal.prepend_agree _ h).mono (leQ _ _)

theorem word_zero : Word (0 : N M) M.empty := by
  refine ⟨fun q => ?_,fun i hi => (M.empty_spec i hi).elim⟩
  exact ⟨fun h => (M.empty_spec q h).elim,fun ⟨i,hi,_⟩ => (M.empty_spec i hi).elim⟩

/-- This is the physical payload in the original actual pool at m,
    not just an abstract postulated injection on a disjoint copy. -/
def payload (P : M.obj) (m n : N M) (w : M.obj) :=
  read M (read M P m.v) (wordName n w).v

theorem payload_code {P : Γ → M.obj} {m n : Γ → N M} {w : Γ → M.obj}
    (dP : V A P) (dm : Num A m) (dn : Num A n) (dw : V A w) :
    V A (fun t => payload (P t) (m t) (n t) (w t)) :=
  (dP.rd dm.v).rd (word_name_code dn dw).v

theorem payload_real {P K : M.obj} (raw : IU311Internal.Raw M P K)
    (m n : N M) (w : M.obj) : M.mem (payload P m n w) (IU311Internal.Cantor M) :=
  (raw.runs m).2.2.1 _ ((IU311Internal.real_iff _ _).mpr ⟨wordName n w,rfl⟩)

theorem payload_in_pool (P : M.obj) (m n : N M) (w : M.obj) :
    IU311Internal.InPool M P (payload P m n w) :=
  ⟨m,(wordName n w).v,(IU311Internal.real_iff _ _).mpr ⟨_,rfl⟩,rfl⟩

theorem payload_readback {P K : M.obj} (raw : IU311Internal.Raw M P K)
    {m m' n n' : N M} {u v : M.obj} (lu : Word n u) (lv : Word n' v)
    (h : payload P m n u = payload P m' n' v) :
    m = m' ∧ n = n' ∧ u = v := by
  have hu := (IU311Internal.real_iff _ _).mpr ⟨wordName n u,rfl⟩
  have hv := (IU311Internal.real_iff _ _).mpr ⟨wordName n' v,rfl⟩
  have e := raw.apart m m' _ _ hu hv h
  subst m'
  exact ⟨rfl,readback lu lv (Real.ext ((raw.runs m).2.1 _ _ hu hv h))⟩

theorem reserved_ne_nonempty {P K : M.obj} (raw : IU311Internal.Raw M P K)
    {m m' n : N M} {u : M.obj} (lu : Word n u) (nonzero : n ≠ 0) :
    payload P m n u ≠ payload P m' 0 M.empty := by
  intro contra
  exact nonzero (payload_readback raw lu word_zero contra).2.1

theorem dense_raw_payloads {P K x : M.obj} (raw : IU311Internal.Raw M P K)
    (hx : M.mem x (IU311Internal.Cantor M)) (width lower : N M) :
    ∃ m, lower ≤ m ∧ ∀ n w, IU311Internal.Near M width x (payload P m n w) := by
  obtain ⟨m,b,h⟩ := raw.dense x hx width lower
  exact ⟨m,b,fun n w => h _ ((IU311Internal.real_iff _ _).mpr ⟨wordName n w,rfl⟩)⟩

theorem payload_continuous {P K : M.obj} (raw : IU311Internal.Raw M P K)
    (m n : N M) (w : M.obj) (q : N M) :
    ∃ s, ∀ v : M.obj, (∀ i : N M, i < n → IU821FO.Agree
        (view M (read M w i.v)) (view M (read M v i.v)) s) →
      IU311Internal.Near M q (payload P m n w) (payload P m n v) := by
  have hw := (IU311Internal.real_iff _ _).mpr ⟨wordName n w,rfl⟩
  obtain ⟨s,h⟩ := (raw.runs m).2.2.2 _ hw q
  refine ⟨s,fun v hi => h (wordName n v).v
    ((IU311Internal.real_iff _ _).mpr ⟨wordName n v,rfl⟩) ?_⟩
  intro i il
  have r := word_name_continuous n w v s hi i il
  exact IU821FO.bit_one.symm.trans ((Iff.of_eq (congrArg (· = (1 : N M)) r)).trans IU821FO.bit_one)

end IU4101BottomWords
