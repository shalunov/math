import IU4101SuccessorDigitBorel
import IU4101LimitAlphabet

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries IU4101MarkerOwnership
open IU4101LimitActualDigits IU4101LimitMarkerDigits IU4101ParentWordLift IU4101OrdinalWords IU4101RawPayload
open IU4101SuccessorDigits IU4101SuccessorDigitBorel IU4101NumericBorel IU4101ActualSuccessorNOR IU4102.Native Classical
noncomputable section
namespace IU4101SuccessorAlphabet
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 58000000
set_option maxRecDepth 15000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def tag (q : N M) : N M :=
  if lo q = 0 then 0 else if lo q = 1 then 1 else S 1

theorem tag_code {q : Γ → N M} (dq : Num A q) : Num A (fun x => tag (q x)) :=
  Num.cond (dq.lo.eq (Num.const 0)) (Num.const 0)
    (Num.cond (dq.lo.eq (Num.const 1)) (Num.const 1) (Num.const (S 1)))

/-- Specialized aliases for every existing successor letter, not a
    replacement of the earlier ordinal alphabet. -/
def oldName (P : RawPlan M) (s r q : N M) :=
  if lo q = 0 then cp (single r) 0
  else if lo q = 1 then actualName r (hi q) else markName P s r (hi q)

theorem old_name_code (P : RawPlan M) {s r q : Γ → N M} (ds : Num A s) (dr : Num A r) (dq : Num A q) :
    Num A (fun x => oldName P (s x) (r x) (q x)) :=
  Num.cond (dq.lo.eq (Num.const 0)) ((single_code dr).cp (Num.const 0))
    (Num.cond (dq.lo.eq (Num.const 1)) (actual_name_code dr dq.hi)
      (mark_name_code P ds dr dq.hi))

def letter (P : RawPlan M) (B C E D : M.obj) (s r q : N M) :=
  symbolAt P B C E D r (oldName P s r q)

theorem letter_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {s r q : Γ → N M}
    (dD : V A D) (ds : Num A s) (dr : Num A r) (dq : Num A q) :
    V A (fun x => letter P B C E (D x) (s x) (r x) (q x)) :=
  symbol_at_code P B C E dD dr (old_name_code P ds dr dq)

theorem dummy_letter {P : RawPlan M} {B C E D : M.obj} {s r q : N M} (ra : active P r)
    (h : lo q = 0) : letter P B C E D s r q = DummyRoot r := by
  have e := IU4101LimitAlphabet.dummy_exact (P:=P) (B:=B) (C:=C) (E:=E) (D:=D) ra
  simp [letter,oldName,h,←e,dummyAt]

theorem actual_letter {P : RawPlan M} {B C E D : M.obj} {s r q : N M} (ra : active P r)
    (h : lo q = 1) : letter P B C E D s r q = ActualRoot P B C E D r (hi q) := by
  simp [letter,oldName,h,nz,actual_root_of_name ra]

theorem marker_letter {P : RawPlan M} {B C E D : M.obj} {s r q : N M}
    (a : lo q ≠ 0) (b : lo q ≠ 1) : letter P B C E D s r q = markAt P B C E D s r (hi q) := by
  simp [letter,oldName,a,b,markAt]

theorem successor_letters_exact {P : RawPlan M} {B C E D x : M.obj} {s r : N M}
    (sa : active P s) (ra : active P r) (sr : IU4102.succ (rank P.I s) (rank P.I r)) :
    M.mem x (Alphabet P B C E D r) ↔ ∃ q : N M, x = letter P B C E D s r q := by
  constructor
  · intro hx
    obtain (h|⟨k,h⟩|⟨u,_,ua,step,a,_,h⟩) := (alphabet_cases ra).mp hx
    · exact ⟨cp 0 0,h.trans (dummy_letter ra (lo_cp _ _)).symm⟩
    · exact ⟨cp 1 k,h.trans (by simpa only [hi_cp] using (actual_letter (s:=s) ra (lo_cp 1 k)).symm)⟩
    · have uv : rank P.I u = rank P.I s := by
        rcases step with g|bad
        · exact IU4101.succUniq P.H g sr
        · exact (bad.1.2 ⟨rank P.I s,sr⟩).elim
      have same : u = s := N.ext (IU4103.unique P.index (uv ▸ ua) sa)
      subst u
      refine ⟨cp (S 1) a,h.trans ?_⟩
      have l : lo (cp (S 1) a) ≠ 0 := by rw [lo_cp]; exact sn _
      have k : lo (cp (S 1) a) ≠ 1 := by rw [lo_cp]; exact (ne_of_lt (next _)).symm
      simpa only [hi_cp] using (marker_letter (P:=P) (B:=B) (C:=C) (E:=E) (D:=D) (s:=s) (r:=r) l k).symm
  · rintro ⟨q,rfl⟩
    exact (alphabet_members P B C E D r _).mpr ⟨_,rfl⟩

def readName (P : RawPlan M) (B C E D : M.obj) (s r : N M) (x : M.obj) :=
  pick 0 (TraceP.Least (fun q => x = letter P B C E D s r q))

theorem read_name_code (P : RawPlan M) (B C E : M.obj) {D x : Γ → M.obj} {s r : Γ → N M}
    (dD : V A D) (ds : Num A s) (dr : Num A r) (dx : V A x) :
    Num A (fun z => readName P B C E (D z) (s z) (r z) (x z)) := by
  unfold readName TraceP.Least
  apply Num.pick
  let i := Num.norm (V.last A)
  apply IU823FO.D.and (dx.up.eq (letter_code P B C E dD.up ds.up dr.up i))
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt i.up).imp (dx.up.up.eq (letter_code P B C E dD.up.up ds.up.up dr.up.up j)).neg

theorem read_name_exact {P : RawPlan M} {B C E D x : M.obj} {s r : N M}
    (sa : active P s) (ra : active P r) (sr : IU4102.succ (rank P.I s) (rank P.I r))
    (hx : M.mem x (Alphabet P B C E D r)) : x = letter P B C E D s r (readName P B C E D s r x) := by
  obtain ⟨n,hn⟩ := TraceP.least_exists ((V.const x).eq
    (letter_code P B C E (V.const D) (Num.const s) (Num.const r) (Num.norm (V.root M))))
    ((successor_letters_exact sa ra sr).mp hx)
  have e : readName P B C E D s r x = n :=
    pick_spec hn (fun _ l => anti (TraceP.Least.le l hn.1) (TraceP.Least.le hn l.1))
  exact e.symm ▸ hn.1

/-- The whole textbook successor rho: zero for a dummy, singleton
    indicator for a marker, and printed two-bit read for an actual. -/
def rho (P : RawPlan M) (B C E D Z : M.obj) (s r q : N M) (t : M.obj) : N M :=
  if lo q = 0 then 0 else if lo q = 1 then actualRho P B C E D Z s r (hi q) t
  else if t = symbolAt P B C E D s (hi q) then 1 else 0

theorem rho_code (P : RawPlan M) (B C E : M.obj)
    {D Z t : Γ → M.obj} {s r q : Γ → N M} (dD : V A D) (dZ : V A Z) (dt : V A t)
    (ds : Num A s) (dr : Num A r) (dq : Num A q) :
    Num A (fun x => rho P B C E (D x) (Z x) (s x) (r x) (q x) (t x)) :=
  Num.cond (dq.lo.eq (Num.const 0)) (Num.const 0)
    (Num.cond (dq.lo.eq (Num.const 1)) (actual_rho_code P B C E dD dZ dt ds dr dq.hi)
      (Num.cond (dt.eq (symbol_at_code P B C E dD ds dq.hi)) (Num.const 1) (Num.const 0)))

theorem dummy_actual_ne {P : RawPlan M} {B C E D : M.obj} {s r q q' : N M}
    (ra : active P r) (x : lo q = 0) (y : lo q' = 1) :
    letter P B C E D s r q ≠ letter P B C E D s r q' := by
  rw [dummy_letter ra x,actual_letter ra y]
  intro h
  exact nz (N.ext (op_inj (op_inj h).2).1).symm

theorem marker_diff_tag {P : RawPlan M} {B C E D : M.obj} {s r q q' : N M}
    (sa : active P s) (ra : active P r) (sr : IU4102.succ (rank P.I s) (rank P.I r))
    (x : lo q = 0 ∨ lo q = 1) (y : lo q' ≠ 0) (z : lo q' ≠ 1) :
    letter P B C E D s r q ≠ letter P B C E D s r q' := by
  rw [marker_letter y z]
  rintro eq
  rcases x with a|a
  · rw [dummy_letter ra a] at eq
    exact marker_not_single sa ra (.inl sr) (hi q') _ eq.symm
  · rw [actual_letter ra a] at eq
    exact marker_not_single sa ra (.inl sr) (hi q') _ eq.symm

theorem marker_rho_eq {P : RawPlan M} {B C E D Z : M.obj} {s r q q' : N M}
    (a0 : lo q ≠ 0) (a1 : lo q ≠ 1) (b0 : lo q' ≠ 0) (b1 : lo q' ≠ 1) :
    (∀ t, M.mem t (Alphabet P B C E D s) → rho P B C E D Z s r q t = rho P B C E D Z s r q' t) ↔
      symbolAt P B C E D s (hi q) = symbolAt P B C E D s (hi q') := by
  constructor
  · intro h
    let t := symbolAt P B C E D s (hi q)
    have z := h t ((alphabet_members P B C E D s _).mpr ⟨hi q,rfl⟩)
    apply Classical.byContradiction
    intro bad
    have impossible : (1 : N M) = 0 := by simpa [rho,t,a0,a1,b0,b1,bad] using z
    exact nz impossible
  · intro h t _
    simp [rho,a0,a1,b0,b1,h]

/-- Whole true lower alphabet separation of all three sorts of
    successor letters. Discrete tag plus rho is exact, including
    aliases and the canonical older-parent incidence bit. -/
theorem rho_reflects {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D Z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r q q' : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (pZ : IU4102.val T (rank P.I r) Z) :
    (tag q = tag q' ∧ ∀ t, M.mem t (Alphabet P B C E D s) →
        rho P B C E D Z s r q t = rho P B C E D Z s r q' t) ↔
      letter P B C E D s r q = letter P B C E D s r q' := by
  have z1 : (0 : N M) ≠ 1 := Ne.symm nz
  have z2 : (0 : N M) ≠ S 1 := Ne.symm (sn _)
  have z3 : (1 : N M) ≠ S 1 := ne_of_lt (next _)
  by_cases a0 : lo q = 0
  · by_cases b0 : lo q' = 0
    · simp [tag,rho,a0,b0,dummy_letter ra]
    · by_cases b1 : lo q' = 1
      · have eh : tag q ≠ tag q' := by simpa [tag,a0,b1,nz] using z1
        exact ⟨fun h => (eh h.1).elim,fun h => (dummy_actual_ne ra a0 b1 h).elim⟩
      · have eh : tag q ≠ tag q' := by simpa [tag,a0,b0,b1] using z2
        exact ⟨fun h => (eh h.1).elim,fun h => (marker_diff_tag sa ra sr (.inl a0) b0 b1 h).elim⟩
  · by_cases a1 : lo q = 1
    · by_cases b0 : lo q' = 0
      · have eh : tag q' ≠ tag q := by simpa [tag,b0,a1,nz] using z1
        exact ⟨fun h => (eh h.1.symm).elim,fun h => (dummy_actual_ne ra b0 a1 h.symm).elim⟩
      · by_cases b1 : lo q' = 1
        · simpa [tag,rho,a1,b1,nz,actual_letter ra] using actual_rho_kernel diagram tw lad ha dx sa ra sr pZ (a:=hi q) (b:=hi q')
        · have eh : tag q ≠ tag q' := by simpa [tag,a1,nz,b0,b1] using z3
          exact ⟨fun h => (eh h.1).elim,fun h => (marker_diff_tag sa ra sr (.inr a1) b0 b1 h).elim⟩
    · by_cases b0 : lo q' = 0
      · have eh : tag q' ≠ tag q := by simpa [tag,b0,a0,a1] using z2
        exact ⟨fun h => (eh h.1.symm).elim,fun h => (marker_diff_tag sa ra sr (.inl b0) a0 a1 h.symm).elim⟩
      · by_cases b1 : lo q' = 1
        · have eh : tag q' ≠ tag q := by simpa [tag,b1,nz,a0,a1] using z3
          exact ⟨fun h => (eh h.1.symm).elim,fun h => (marker_diff_tag sa ra sr (.inr b1) a0 a1 h.symm).elim⟩
        · rw [marker_letter a0 a1,marker_letter b0 b1]
          have et : tag q = tag q' := by simp [tag,a0,a1,b0,b1]
          rw [and_iff_right et,marker_rho_eq a0 a1 b0 b1]
          exact ⟨mark_preserves sa ra (.inl sr),fun eq => (mark_owner sa sa ra (.inl sr) (.inl sr) _ _ eq).2⟩


theorem read_name_least {P : RawPlan M} {B C E D x : M.obj} {s r : N M}
    (sa : active P s) (ra : active P r) (sr : IU4102.succ (rank P.I s) (rank P.I r))
    (hx : M.mem x (Alphabet P B C E D r)) :
    TraceP.Least (fun q => x = letter P B C E D s r q) (readName P B C E D s r x) := by
  obtain ⟨n,hn⟩ := TraceP.least_exists ((V.const x).eq
    (letter_code P B C E (V.const D) (Num.const s) (Num.const r) (Num.norm (V.root M))))
    ((successor_letters_exact sa ra sr).mp hx)
  have e : readName P B C E D s r x = n :=
    pick_spec hn (fun _ l => anti (TraceP.Least.le l hn.1) (TraceP.Least.le hn l.1))
  exact e.symm ▸ hn

end IU4101SuccessorAlphabet
