import IU4101CanonicalLimitPacket

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101CanonicalLimitPacket IU4101LimitFreeBranch IU4101LimitActualPath IU4101ActualRankQueries
open IU4101LimitMarkerDigits IU4101OrdinalRecordRoster IU4101InternalEnumeration IU4101LookupBank IU4102.Native Classical
noncomputable section
namespace IU4101CanonicalLimitRoster
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def branchAt (P : RawPlan M) (L W B C E D : M.obj) (r t : N M) :=
  branch P L W B C E D r (lo t) (lo (hi t)) (hi (hi t))

theorem branch_at_code (P : RawPlan M) (L W B C E : M.obj) {D : Γ → M.obj}
    {r t : Γ → N M} (dD : V A D) (dr : Num A r) (dt : Num A t) :
    V A (fun x => branchAt P L W B C E (D x) (r x) (t x)) :=
  branch_code P L W B C E dD dr dt.lo dt.hi.lo dt.hi.hi

theorem physical_branch_recovers_scalar {P : RawPlan M} {L W B C E D z : M.obj}
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) {s t : N M}
    (e : branchAt P L W B C E D r s = branchAt P L W B C E D r t) :
    lo (hi s) = lo (hi t) := by
  obtain ⟨_,_,rs,_⟩ := actual_canonical_branch trees zz allocated ar lr (lo s) (lo (hi s)) (hi (hi s))
  obtain ⟨_,_,rt,_⟩ := actual_canonical_branch trees zz allocated ar lr (lo t) (lo (hi t)) (hi (hi t))
  let f := limitLine P L W B C E D r (lo s) (lo (hi s)) (hi (hi s))
  let g := limitLine P L W B C E D r (lo t) (lo (hi t)) (hi (hi t))
  have eq : f = g := by
    apply IU311Internal.On.ext
      (extend_line_spec P L W B C E D r (lo (lo s)) (lo (hi s)) (lo (hi (hi s))) _ _).1
      (extend_line_spec P L W B C E D r (lo (lo t)) (lo (hi t)) (lo (hi (hi t))) _ _).1
    intro j jω
    let i : N M := ⟨j,jω⟩
    have z := rs i
    change rankedRecord P B C E D (beforeRank P (rungIndex P L r i)) (rungIndex P L r i)
      (asN M (read M (branchAt P L W B C E D r s) i.v)) = read M f i.v at z
    rw [e] at z
    exact z.symm.trans (rt i)
  exact (recover_last_start eq).2.1

def First (P : RawPlan M) (L W B C E D : M.obj) (r t : N M) :=
  ∀ j : N M, j < t → branchAt P L W B C E D r j ≠ branchAt P L W B C E D r t

theorem first_code (P : RawPlan M) (L W B C E : M.obj) {D : Γ → M.obj} {r t : Γ → N M}
    (dD : V A D) (dr : Num A r) (dt : Num A t) :
    IU823FO.D A (fun x => First P L W B C E (D x) (r x) (t x)) := by
  apply IU823FO.D.allN
  let j := Num.norm (V.last A)
  exact (j.lt dt.up).imp (((branch_at_code P L W B C E dD.up dr.up j).eq
    (branch_at_code P L W B C E dD dr dt).up).neg)

def firstIndices (P : RawPlan M) (L W B C E D : M.obj) (r : N M) :=
  IU311Internal.cut M M.omega (fun t => First P L W B C E D r (asN M t))

theorem first_indices_code (P : RawPlan M) (L W B C E : M.obj) {D : Γ → M.obj} {r : Γ → N M}
    (dD : V A D) (dr : Num A r) :
    V A (fun x => firstIndices P L W B C E (D x) (r x)) :=
  IU311Internal.vCut (V.const _) (first_code P L W B C E dD.up dr.up (Num.norm (V.last A)))

theorem first_indices_read (P : RawPlan M) (L W B C E D : M.obj) (r t : N M) :
    M.mem t.v (firstIndices P L W B C E D r) ↔ First P L W B C E D r t := by
  have h := IU311Internal.mem_cut M.omega
    (first_code P L W B C E (V.const D) (Num.const r) (Num.norm (V.root M))) t.v
  rwa [asN_v,and_iff_right t.ok] at h

theorem first_for_branch {P : RawPlan M} {L W B C E D v : M.obj} {r : N M}
    (h : ∃ t : N M, branchAt P L W B C E D r t = v) :
    ∃ t : N M, M.mem t.v (firstIndices P L W B C E D r) ∧ branchAt P L W B C E D r t = v := by
  obtain ⟨t,he,least⟩ := TraceP.least_exists
    ((branch_at_code P L W B C E (V.const D) (Num.const r) (Num.norm (V.root M))).eq
      (V.const v)) h
  exact ⟨t,(first_indices_read P L W B C E D r t).mpr (fun k hk e => least k hk (e.trans he)),he⟩

theorem first_indices_unbounded {P : RawPlan M} {L W B C E D z : M.obj}
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) :
    IU4101InternalEnumeration.Unbounded (firstIndices P L W B C E D r) := by
  intro n
  let f (a : N M) := lo (hi a)
  let m := S (stack f n)
  let q := cp (0 : N M) (cp m 0)
  have ex : ∃ t, branchAt P L W B C E D r t = branchAt P L W B C E D r q := ⟨q,rfl⟩
  obtain ⟨t,member,e⟩ := first_for_branch ex
  have scalar : f t = m := (physical_branch_recovers_scalar trees zz allocated ar lr e).trans
    (by rw [hi_cp,lo_cp])
  refine ⟨t,?_,member⟩
  rcases IU823FO.total n t with l|lt
  · exact l
  · have bound := stack_traces_bound (f:=f) (graph_exists (Num.norm (V.root M)).hi.lo) lt
    rw [scalar] at bound
    exact (nlt bound (next _)).elim

def codeAt (P : RawPlan M) (L W B C E D : M.obj) (r j : N M) :=
  enum (firstIndices P L W B C E D r) j

theorem code_at_code (P : RawPlan M) (L W B C E : M.obj) {D : Γ → M.obj}
    {r j : Γ → N M} (dD : V A D) (dr : Num A r) (dj : Num A j) :
    Num A (fun x => codeAt P L W B C E (D x) (r x) (j x)) :=
  enum_code (first_indices_code P L W B C E dD dr) dj

def rankedBranch (P : RawPlan M) (L W B C E D : M.obj) (r j : N M) :=
  branchAt P L W B C E D r (codeAt P L W B C E D r j)

theorem ranked_branch_code (P : RawPlan M) (L W B C E : M.obj)
    {D : Γ → M.obj} {r j : Γ → N M} (dD : V A D) (dr : Num A r) (dj : Num A j) :
    V A (fun x => rankedBranch P L W B C E (D x) (r x) (j x)) :=
  branch_at_code P L W B C E dD dr (code_at_code P L W B C E dD dr dj)

def limitRow (P : RawPlan M) (L W B C E D : M.obj) (r : N M) :=
  graphSet M.omega (fun j => rankedBranch P L W B C E D r (asN M j))

theorem limit_row_code (P : RawPlan M) (L W B C E : M.obj) {D : Γ → M.obj} {r : Γ → N M}
    (dD : V A D) (dr : Num A r) :
    V A (fun t => limitRow P L W B C E (D t) (r t)) :=
  graphSet_code (V.const _) (ranked_branch_code P L W B C E dD.up dr.up (Num.norm (V.last A)))

/-- One genuine old-model omega bijection onto exactly the physically
realized prescribed-prefix branches at the actual arbitrary limit,
with duplicates removed by first occurrence. -/
theorem limit_roster_actual {P : RawPlan M} {L W B C E D z : M.obj}
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) :
    let f := limitRow P L W B C E D r
    IU4102.graph f (IU4102.el M.omega) (fun v => IU4103.maps v M.omega M.omega) ∧
    IU4101.inj f ∧
    (∀ j : N M, read M f j.v = rankedBranch P L W B C E D r j) ∧
    ∀ v, (∃ j : N M, read M f j.v = v) ↔ ∃ t : N M, branchAt P L W B C E D r t = v := by
  have u := first_indices_unbounded (B:=B) (C:=C) (E:=E) (D:=D) trees zz allocated ar lr
  have inh (j : N M) : IU4103.maps (rankedBranch P L W B C E D r j) M.omega M.omega :=
    (actual_canonical_branch trees zz allocated ar lr _ _ _).1
  have first (j : N M) : First P L W B C E D r (codeAt P L W B C E D r j) :=
    (first_indices_read P L W B C E D r _).mp (enum_mem u j)
  have eq (i j : N M) (h : rankedBranch P L W B C E D r i = rankedBranch P L W B C E D r j) : i = j := by
    let a := codeAt P L W B C E D r i
    let b := codeAt P L W B C E D r j
    have ab : a = b := by
      rcases IU823FO.total a b with (e|lt)|gt
      · exact e
      · exact ((first j) a lt h).elim
      · exact ((first i) b gt h.symm).elim
    exact enum_injective u ab
  obtain ⟨g,rd⟩ := built_graph M.omega (P:=fun v => IU4103.maps v M.omega M.omega)
    (ranked_branch_code P L W B C E (V.const D) (Num.const r) (Num.norm (V.root M)))
    (fun j _ => inh (asN M j))
  have eval (k : N M) : IU4102.val (limitRow P L W B C E D r) k.v (rankedBranch P L W B C E D r k) :=
    (rd k.v _).mpr ⟨k.ok,by rw [asN_v]⟩
  have reads (k : N M) := read_old g (eval k)
  refine ⟨g,?_,reads,fun v => ⟨?_,?_⟩⟩
  · intro a b v av bv
    let i : N M := ⟨a,(IU4103.typed g av).1⟩
    let j : N M := ⟨b,(IU4103.typed g bv).1⟩
    exact congrArg N.v (eq i j ((IU4103.unique g (eval i) av).trans (IU4103.unique g bv (eval j))))
  · rintro ⟨i,h⟩
    exact ⟨codeAt P L W B C E D r i,(reads i).symm.trans h⟩
  · intro h
    obtain ⟨t,ht,et⟩ := first_for_branch h
    obtain ⟨i,ei⟩ := enum_onto u ht
    refine ⟨i,(reads i).trans ?_⟩
    exact (congrArg (branchAt P L W B C E D r) ei).trans et

end IU4101CanonicalLimitRoster
