import IU4101RankLocalNOR

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101NumericBorel IU4101CircuitExtension IU4101RankLocalNOR IU4101UniformRawLeaf
open IU4101RawCoordinates IU4101RawPayload IU4101RawNameCircuit IU4101SignedBasis IU4101FiniteBasis
open IU4101UniformRankEquations IU4101LimitLocation IU4102.Native Classical
noncomputable section
namespace IU4101ActualRankQueries
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 27000000
set_option maxRecDepth 11800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def active (P : RawPlan M) (r : N M) := IU4102.val P.I (rank P.I r) r.v

theorem active_code (P : RawPlan M) : TestCode (active P) := by
  intro Γ A r dr
  exact (((rank_code (V.const P.I) dr).ord dr.v).mem (V.const P.I)).congr
    (fun _ => (val_iff _ _ _).symm)

theorem active_read {P : RawPlan M} {r : N M} {i : M.obj} (ir : IU4102.val P.I i r.v) :
    rank P.I r = i ∧ active P r := by
  have e := rank_spec P.one ir
  exact ⟨e,show IU4102.val P.I (rank P.I r) r.v from e.symm ▸ ir⟩

theorem active_mem {P : RawPlan M} {r : N M} (ok : active P r) :
    M.mem (rank P.I r) P.a := (IU4103.typed P.index ok).1

theorem index_at (P : RawPlan M) {i : M.obj} (ia : M.mem i P.a) :
    ∃ r : N M, rank P.I r = i ∧ active P r := by
  obtain ⟨j,h⟩ := IU4103.total P.index ia
  exact ⟨⟨j,(IU4103.typed P.index h).2⟩,active_read h⟩

def query (P : RawPlan M) (B E D : M.obj) (q : N M) :=
  active P (lo q) ∧ Eqv B E (rank P.I (lo q)) D (lo (hi q)) (hi (hi q))

theorem query_code (P : RawPlan M) (B E : M.obj) : TruthRel (query P B E) := by
  intro Γ A D q dd dq
  exact (active_code P dq.lo).and
    (eqv_code B E (rank_code (V.const P.I) dq.lo) dd dq.hi.lo dq.hi.hi)

theorem succ_code {i j : Γ → M.obj} (di : V A i) (dj : V A j) :
    IU823FO.D A (fun a => IU4102.succ (i a) (j a)) := by
  let s (n : Nat) : Γ → M.obj := if n = 0 then i else j
  have ds (n : Nat) : V A (s n) := by
    by_cases h : n = 0
    · simpa [s,h] using di
    · simpa [s,h] using dj
  exact (of_formula (IU4103.succF 0 1) ds).congr (fun a => by
    simpa [s] using IU4103.succS (fun n => s n a) 0 1)

variable {P : RawPlan M} {C R B E : M.obj}

def negLeaf (P : RawPlan M) (r a : N M) :=
  singleWord (negativeCode (readLeaf P (cp r a)))

theorem neg_leaf_code (P : RawPlan M) : TriCode (fun r a j => j = negLeaf P r a) := by
  intro Γ A r a j dr da dj
  have leaf := leaf_code P (dr.cp da)
  exact dj.eq ((Num.const (1 : N M)).tab ((leaf.cp (Num.const 1)).s.up))

def rawB (P : RawPlan M) (R B E : M.obj) : Block P R (query P B E) :=
  atom R (query P B E) (fun r a j => j = negLeaf P r a) noTri
    (neg_leaf_code P) no_tri_code (query_code P B E) (fun _ _ _ h => h.elim)

theorem raw_read (basis : Refined P C R) {r : N M} (ok : active P r)
    {D : M.obj} (dx : M.mem D P.X) (a : N M) :
    Denotes (rawB P R B E) D r a ↔
      RawTest D (rank P.I r) (lo a).v (lo (hi a)).v (hi (hi a)).v := by
  change ((¬ ∃ j : N M, j = negLeaf P r a ∧ IU4102.row R j.v D) ∧
    (¬ ∃ q : N M, noTri r a q ∧ query P B E D q)) ↔ _
  simp only [noTri,false_and,exists_false,not_false_eq_true,and_true]
  have e : (∃ j : N M, j = negLeaf P r a ∧ IU4102.row R j.v D) ↔
      IU4102.row R (negLeaf P r a).v D :=
    ⟨fun ⟨j,h,z⟩ => h ▸ z,fun z => ⟨_,rfl,z⟩⟩
  rw [e]
  unfold negLeaf
  rw [(basis.single (readLeaf P (cp r a)) D).2,and_iff_right dx,not_not]
  have h := physical_leaf P basis (q:=cp r a) (by simpa only [active,lo_cp] using ok) dx
  simpa only [lo_cp,hi_cp] using ((basis.single (readLeaf P (cp r a)) D).1).symm.trans h

theorem base_digit {D z : M.obj} (dx : M.mem D P.X) (za : M.mem z P.a)
    (zv : IU4102.void z) (k n m : N M) :
    (RawTest D z k.v n.v m.v ↔ read M (rawPath z D k) n.v = m.v) ∧
      M.mem (read M (rawPath z D k) n.v) M.omega := by
  have raw := (P.raw D).mp dx
  obtain ⟨f,zf⟩ := IU4103.total raw.family za
  have gf := raw.base z f zf zv
  obtain ⟨d,kd⟩ := IU4103.total gf k.ok
  have gd := (IU4103.typed gf kd).2
  unfold rawPath
  rw [read_old raw.family zf,read_old gf kd]
  have nv := legal_read_old gd n.ok
  exact ⟨(rawTestDigit raw zf gf kd (.inl zv)).trans ⟨read_old gd,fun e => e ▸ nv⟩,
    bitsInsideOmega P.H P.hw (IU4103.typed gd nv).2⟩

theorem succ_mask {i j D : M.obj} (ja : M.mem j P.a) (sj : IU4102.succ i j)
    (dx : M.mem D P.X) (k n : N M) :
    RawTest D j k.v n.v (0 : N M).v ↔ M.mem n.v (rawPath j D k) := by
  have raw := (P.raw D).mp dx
  obtain ⟨f,jf⟩ := IU4103.total raw.family ja
  have gf := raw.successor _ _ _ jf sj
  obtain ⟨d,kd⟩ := IU4103.total gf k.ok
  unfold rawPath
  rw [read_old raw.family jf,read_old gf kd]
  exact rawTestBit raw jf kd sj

def badBase (P : RawPlan M) (R B E : M.obj) : Block P R (query P B E) :=
  andB (pull (rawB P R B E) (fun q => cp (lo (lo q)) (hi q)) (fun d => d.lo.lo.cp d.hi))
    (notB (pull (rawB P R B E) (fun q => cp (hi (lo q)) (hi q)) (fun d => d.lo.hi.cp d.hi)))

def zeroB (P : RawPlan M) (R B E : M.obj) := notB (existsB (badBase P R B E))

theorem zero_read (basis : Refined P C R) {r : N M} (ok : active P r)
    (zv : IU4102.void (rank P.I r)) {D : M.obj} (dx : M.mem D P.X) (a : N M) :
    Denotes (zeroB P R B E) D r a ↔
      ∀ n : N M, read M (rawPath (rank P.I r) D (lo a)) n.v =
        read M (rawPath (rank P.I r) D (hi a)) n.v := by
  let z := rank P.I r
  have za : M.mem z P.a := active_mem ok
  have h (q : N M) : Denotes (badBase P R B E) D r q ↔
      read M (rawPath z D (lo (lo q))) (lo (hi q)).v = (hi (hi q)).v ∧
      read M (rawPath z D (hi (lo q))) (lo (hi q)).v ≠ (hi (hi q)).v := by
    unfold badBase
    rw [and_read,not_read]
    change Denotes (rawB P R B E) D r (cp (lo (lo q)) (hi q)) ∧
      ¬ Denotes (rawB P R B E) D r (cp (hi (lo q)) (hi q)) ↔ _
    rw [raw_read basis ok dx,raw_read basis ok dx]
    simp only [lo_cp,hi_cp]
    exact and_congr (base_digit dx za zv _ _ _).1 (not_congr (base_digit dx za zv _ _ _).1)
  unfold zeroB
  rw [not_read,exists_read]
  constructor
  · intro no n
    let m : N M := ⟨_,(base_digit dx za zv (lo a) n 0).2⟩
    exact Classical.byContradiction fun ne => no ⟨cp a (cp n m), lo_cp _ _,
      (h _).mpr (by
        simp only [lo_cp,hi_cp,m,true_and]
        exact fun e => ne e.symm)⟩
  · rintro e ⟨q,hq,h'⟩
    have u := (h q).mp h'
    exact u.2 ((congrArg (fun w => read M (rawPath z D (hi w)) (lo (hi q)).v) hq).trans
      ((e (lo (hi q))).symm.trans
        ((congrArg (fun w => read M (rawPath z D (lo w)) (lo (hi q)).v) hq).symm.trans u.1)))

end IU4101ActualRankQueries
