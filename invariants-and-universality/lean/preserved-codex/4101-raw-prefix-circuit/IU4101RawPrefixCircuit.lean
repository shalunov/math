import IU4101RawNameCircuit
import IU4101BottomCertificates

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101BottomBoard IU4101BottomWords IU4101BottomRecords IU4101RawNameCircuit
open IU4101FiniteBasis IU4101SignedBasis Classical
noncomputable section
namespace IU4101RawPrefixCircuit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def constantCheck (v b : N M) : N M := if v = b then 0 else S (negativeCode 0)

theorem constant_check_code {v b : Γ → N M} (dv : Num A v) (db : Num A b) :
    Num A (fun t => constantCheck (v t) (b t)) := Num.cond (dv.eq db) (Num.const 0) (Num.const _)

theorem zero_old_row (P : RawPlan M) (x : M.obj) :
    IU4102.row P.O (0 : N M).v x ↔ M.mem x P.X := by
  apply oldRow_blank
  rintro ⟨i,k,n,m,c⟩
  obtain ⟨q,h,b,s,rest⟩ := c
  exact M.empty_spec q ((s q).mpr (.inr rfl))

theorem constant_check_exact (P : RawPlan M) {C R x : M.obj} (basis : Refined P C R)
    (hx : M.mem x P.X) (v b : N M) :
    Test C x (constantCheck v b) ↔ v = b := by
  by_cases e : v = b
  · simp [constantCheck,e,Test]
  · rw [constantCheck,ite_eq_right e]
    have r : Test C x (S (negativeCode 0)) ↔ IU4102.row C (negativeCode 0).v x := by
      simp [Test,sn]
    rw [r,basis.signed_rows]
    unfold signed negativeCode
    rw [hi_cp,lo_cp,ite_eq_right nz,zero_old_row]
    simp [e,hx]

theorem letter_test_exact (P : RawPlan M) {C R z x : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X) (k n b : N M) :
    Test C x (S (positiveCode (coordOf P z k n b))) ↔ bit (rawName z x k) n = b := by
  have v : Test C x (S (positiveCode (coordOf P z k n b))) ↔
      IU4102.row C (positiveCode (coordOf P z k n b)).v x := by simp [Test,sn]
  rw [v,basis.signed_rows,and_iff_right hx,pos_spec]
  exact actual_raw_bit P za zv hx k n b

theorem offset_code {a i : Γ → N M} (da : Num A a) (di : Num A i) :
    Num A (fun t => offset (a t) (i t)) := by
  unfold offset
  apply Num.pick
  exact di.up.eq (da.up.add (Num.norm (V.last A)))

def letterCheck (P : RawPlan M) (z : M.obj) (k n b : N M) :=
  let tag := IU311Internal.prefixTag (1 : N M)
  if k = 0 then constantCheck (bit (dummy M) n) b
  else if n < lo tag then constantCheck (IU823FO.bool (look tag n)) b
  else S (positiveCode (coordOf P z (pred k) (offset (lo tag) n) b))

theorem letter_check_code (P : RawPlan M) (z : M.obj) {k n b : Γ → N M}
    (dk : Num A k) (dn : Num A n) (db : Num A b) :
    Num A (fun t => letterCheck P z (k t) (n t) (b t)) := by
  let h : Num A (fun _ => IU311Internal.prefixTag (1 : N M)) := Num.const _
  exact Num.cond (dk.eq (Num.const 0))
    (constant_check_code ((RV.const (dummy M)).bit.call dn) db)
    (Num.cond (dn.lt h.lo) (constant_check_code (h.look dn).bool db)
      (((coord_of_code P z dk.pred (offset_code h.lo dn) db).cp (Num.const 0)).s))

theorem letter_check_exact (P : RawPlan M) {C R z x : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X) (k n b : N M) :
    Test C x (letterCheck P z k n b) ↔ bit (nameAt z x k) n = b := by
  unfold letterCheck nameAt
  dsimp only
  by_cases h : k = 0
  · rw [ite_eq_left h,ite_eq_left h]
    exact constant_check_exact P basis hx _ _
  · rw [ite_eq_right h,ite_eq_right h]
    unfold letter
    rw [IU311Internal.prepend_bit,IU311Internal.prefixDigits]
    by_cases hn : n < lo (IU311Internal.prefixTag (1 : N M))
    · simp only [hn,ite_true]
      exact constant_check_exact P basis hx _ _
    · simp only [hn,ite_false]
      exact letter_test_exact P basis za zv hx _ _ _

def wordBitCheck (P : RawPlan M) (z : M.obj) (w i b : N M) :=
  if lo i = 0 then constantCheck (if hi i = lo w then 1 else 0) b
  else if pred (lo i) < lo w then letterCheck P z (look w (pred (lo i))) (hi i) b
  else constantCheck 0 b

theorem word_bit_check_code (P : RawPlan M) (z : M.obj) {w i b : Γ → N M}
    (dw : Num A w) (di : Num A i) (db : Num A b) :
    Num A (fun t => wordBitCheck P z (w t) (i t) (b t)) :=
  Num.cond (di.lo.eq (Num.const 0))
    (constant_check_code (Num.cond (di.hi.eq dw.lo) (Num.const 1) (Num.const 0)) db)
    (Num.cond (di.lo.pred.lt dw.lo) (letter_check_code P z (dw.look di.lo.pred) di.hi db)
      (constant_check_code (Num.const 0) db))

theorem word_bit_check_exact (P : RawPlan M) {C R z x : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X) (w i b : N M) :
    Test C x (wordBitCheck P z w i b) ↔ bit (wordName (lo w) (wordAt z x w)) i = b := by
  rw [name_bit]
  unfold wordBitCheck IU4101BottomWords.digit
  by_cases h : lo i = 0
  · rw [ite_eq_left h,ite_eq_left h]
    exact constant_check_exact P basis hx _ _
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases q : pred (lo i) < lo w
    · rw [ite_eq_left q,ite_eq_left q,bit_word_inputs z x w _ q,view_eq]
      exact letter_check_exact P basis za zv hx _ _ _
    · rw [ite_eq_right q,ite_eq_right q]
      exact constant_check_exact P basis hx _ _

def physicalPrefix (P : RawPlan M) (z : M.obj) (w u : N M) :=
  tab (lo u) (fun i => wordBitCheck P z w i (IU823FO.bool (look u i)))

theorem physical_prefix_code (P : RawPlan M) (z : M.obj) {w u : Γ → N M}
    (dw : Num A w) (du : Num A u) :
    Num A (fun t => physicalPrefix P z (w t) (u t)) := by
  let i := Num.norm (V.last A)
  exact du.lo.tab (word_bit_check_code P z dw.up i (du.up.look i).bool)

theorem actual_word_prefix_basis (P : RawPlan M) {C R z x : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X) (w u : N M) :
    IU4102.row R (physicalPrefix P z w u).v x ↔ Fits (wordName (lo w) (wordAt z x w)) u := by
  rw [basis.rows,and_iff_right hx]
  let f (i : N M) := wordBitCheck P z w i (IU823FO.bool (look u i))
  have df : Inside f := by
    let i := Num.norm (V.root M)
    exact graph_exists (word_bit_check_code P z (Num.const w) i ((Num.const u).look i).bool)
  have e (i : N M) (iu : i < lo u) :
      look (physicalPrefix P z w u) i = f i := look_tab df iu
  have len : lo (physicalPrefix P z w u) = lo u := lo_tab _ _
  unfold AllTests Fits IU4101Cantor.Fits
  rw [len]
  apply forall_congr'
  intro i
  constructor
  · intro p iu
    have h := p iu
    rw [e i iu] at h
    exact (word_bit_check_exact P basis za zv hx _ _ _).mp h
  · intro p iu
    rw [e i iu]
    exact (word_bit_check_exact P basis za zv hx _ _ _).mpr (p iu)


def poolDigit (P : M.obj) (m : N M) (r : Real M) (n : N M) :=
  bit (view M (read M (read M P m.v) r.v)) n

def PoolWitness (P : M.obj) (m n b u : N M) :=
  ∀ x, M.mem x (IU311Internal.Cantor M) → Fits (view M x) u →
    poolDigit P m (view M x) n = b

theorem pool_witness_code {P : Γ → M.obj} {m n b u : Γ → N M}
    (dP : V A P) (dm : Num A m) (dn : Num A n) (db : Num A b) (du : Num A u) :
    D A (fun t => PoolWitness (P t) (m t) (n t) (b t) (u t)) := by
  apply D.all
  let x := V.last A
  let r := RV.view x
  exact (x.mem (V.const _)).imp ((IU4101Cantor.fits_def r du.up).imp
    (((RV.view ((dP.up.rd dm.up.v).rd r.v)).bit.call dn.up).eq db.up))

def poolWord (m n b u : N M) := cp m (cp n (cp b u))

def poolTable (P : M.obj) :=
  IU311Internal.cut M M.omega
    (fun i => let k := asN M i; PoolWitness P (lo k) (lo (hi k)) (lo (hi (hi k))) (hi (hi (hi k))))

theorem pool_table_exact (P : M.obj) (m n b u : N M) :
    M.mem (poolWord m n b u).v (poolTable P) ↔ PoolWitness P m n b u := by
  unfold poolTable
  let i := Num.norm (V.root M)
  rw [IU311Internal.mem_cut _ (pool_witness_code (V.const P) i.lo i.hi.lo i.hi.hi.lo i.hi.hi.hi),
    and_iff_right (poolWord m n b u).ok,asN_v,poolWord,lo_cp,hi_cp,lo_cp,hi_cp,lo_cp,hi_cp]

theorem pool_witness_complete {P K : M.obj} (raw : IU311Internal.Raw M P K)
    (m n b : N M) (r : Real M) :
    poolDigit P m r n = b ↔
      ∃ u : N M, M.mem (poolWord m n b u).v (poolTable P) ∧ Fits r u := by
  have rr : M.mem r.v (IU311Internal.Cantor M) :=
    (IU311Internal.real_iff _ _).mpr ⟨r,rfl⟩
  constructor
  · intro eq
    obtain ⟨w,modulus⟩ := (raw.runs m).2.2.2 _ rr (S n)
    let u := tab w (bit r)
    have pr : Fits r u := IU4101BottomCertificates.prefix_exact r w
    refine ⟨u,(pool_table_exact P m n b u).mpr (fun y yy ff => ?_),pr⟩
    obtain ⟨s,sy⟩ := (IU311Internal.real_iff _ _).mp yy
    rw [sy,view_eq] at ff ⊢
    have close (i : N M) (iw : i < w) : M.mem i.v r.v ↔ M.mem i.v y := by
      have il : i < lo u := by rwa [lo_tab]
      have e := (pr i il).trans (ff i il).symm
      rw [sy]
      exact IU821FO.bit_one.symm.trans ((Iff.of_eq (congrArg (· = (1 : N M)) e)).trans IU821FO.bit_one)
    have same := modulus y yy close n (next n)
    have rb := (raw.runs m).2.2.1 _ rr
    have sb := (raw.runs m).2.2.1 _ yy
    obtain ⟨pr,er⟩ := (IU311Internal.real_iff _ _).mp rb
    obtain ⟨ps,es⟩ := (IU311Internal.real_iff _ _).mp sb
    rw [sy] at es
    have v : poolDigit P m s n = poolDigit P m r n := by
      rw [sy,er,es] at same
      unfold poolDigit
      rw [er,es,view_eq,view_eq]
      unfold bit
      simp only [same]
    exact v.trans eq
  · rintro ⟨u,mem,hr⟩
    have q := (pool_table_exact P m n b u).mp mem r.v rr (by rwa [view_eq])
    rwa [view_eq] at q

def opposite (b : N M) : N M := if IU823FO.bool b = 0 then 1 else 0

theorem opposite_code {b : Γ → N M} (db : Num A b) :
    Num A (fun t => opposite (b t)) :=
  Num.cond (db.bool.eq (Num.const 0)) (Num.const 1) (Num.const 0)

theorem not_opposite_bit (r : Real M) (n b : N M) :
    bit r n ≠ opposite b ↔ bit r n = IU823FO.bool b := by
  have q : (0 : N M) ≠ 1 := nz.symm
  by_cases a : b = 0 <;> rcases bit_cases r n with h|h <;> simp [a,h,opposite,IU823FO.bool,nz,q]

def wrongPoolPrefix (P : RawPlan M) (z P₀ : M.obj) (i j : N M) :=
  ∃ u : N M, M.mem (poolWord (lo (lo i)) (lo (hi i)) (opposite (hi (hi i))) u).v (poolTable P₀) ∧
    j = physicalPrefix P z (hi (lo i)) u

theorem wrong_pool_prefix_code (P : RawPlan M) (z P₀ : M.obj) {i j : Γ → N M}
    (di : Num A i) (dj : Num A j) :
    D A (fun t => wrongPoolPrefix P z P₀ (i t) (j t)) := by
  apply D.exN
  let u := Num.norm (V.last A)
  let m := di.lo.lo.up
  let n := di.hi.lo.up
  let b := opposite_code di.hi.hi.up
  exact ((m.cp (n.cp (b.cp u))).v.mem (V.const _)).and
    (dj.up.eq (physical_prefix_code P z di.lo.hi.up u))

theorem actual_wrong_pool_prefix (P : RawPlan M) {C R z x P₀ K : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X)
    (raw : IU311Internal.Raw M P₀ K) (i n b : N M) :
    (∃ j : N M, wrongPoolPrefix P z P₀ (cp i (cp n b)) j ∧ IU4102.row R j.v x) ↔
      bit (view M (outputAt P₀ z x i)) n = opposite b := by
  change _ ↔ poolDigit P₀ (lo i) (wordName (lo (hi i)) (wordAt z x (hi i))) n = opposite b
  rw [pool_witness_complete raw]
  constructor
  · rintro ⟨j,⟨u,m,rfl⟩,h⟩
    simp only [lo_cp,hi_cp] at m h
    exact ⟨u,m,(actual_word_prefix_basis P basis za zv hx _ _).mp h⟩
  · rintro ⟨u,m,h⟩
    refine ⟨physicalPrefix P z (hi i) u,⟨u,?_,?_⟩,(actual_word_prefix_basis P basis za zv hx _ _).mpr h⟩
    · simpa only [lo_cp,hi_cp] using m
    · rw [lo_cp]

/-- A single actual input-independent Borel matrix on the original
    signed basis reads all finite observation bits of every bottom
    record payload, including the bits of the chosen pool embedding. -/
theorem actual_bottom_payload_bit_circuit (P : RawPlan M) {C R z P₀ K : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (raw : IU311Internal.Raw M P₀ K) :
    ∃ L, IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega M.empty ∧
      ∀ x, M.mem x P.X → ∃ t, IU4101.Eval M.omega R M.empty L x t ∧
        ∀ i n b : N M, M.mem (cp i (cp n b)).v t ↔
          bit (view M (outputAt P₀ z x i)) n = IU823FO.bool b := by
  obtain ⟨L,ml,wf,go⟩ := actual_negated_union_circuit R
    (wrongPoolPrefix P z P₀) (wrong_pool_prefix_code P z P₀)
  refine ⟨L,ml,wf,fun x hx => ?_⟩
  obtain ⟨t,e,h⟩ := go x
  exact ⟨t,e,fun i n b => (h _).trans
    ((not_congr (actual_wrong_pool_prefix P basis za zv hx raw i n b)).trans (not_opposite_bit _ _ _))⟩

end IU4101RawPrefixCircuit
