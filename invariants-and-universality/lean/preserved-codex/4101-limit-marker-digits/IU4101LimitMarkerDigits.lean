import IU4101OrdinalWords

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries
open IU4101ParentWordLift IU4101OrdinalWords IU4101RawPayload IU4101LimitLocation IU4102.Native Classical
noncomputable section
namespace IU4101LimitMarkerDigits
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 43000000
set_option maxRecDepth 14300
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def rungIndex (P : RawPlan M) (L : M.obj) (r j : N M) :=
  rankIndex P (rung L (rank P.I r) j)

theorem rung_value_code (P : RawPlan M) (L : M.obj) {r j : Γ → N M} (dr : Num A r) (dj : Num A j) :
    V A (fun x => rung L (rank P.I (r x)) (j x)) :=
  ((V.const L).rd (rank_code (V.const P.I) dr)).rd dj.v

theorem rung_index_code (P : RawPlan M) (L : M.obj) {r j : Γ → N M} (dr : Num A r) (dj : Num A j) :
    Num A (fun x => rungIndex P L (r x) (j x)) :=
  rank_index_code P (rung_value_code P L dr dj)

theorem rung_actual {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (j : N M) :
    M.mem (rung L (rank P.I r) j) (rank P.I r) ∧ active P (rungIndex P L r j) ∧
      rank P.I (rungIndex P L r j) = rung L (rank P.I r) j := by
  let u := rank P.I r
  have ua := active_mem ar
  obtain ⟨s,js⟩ := (diagram.toFixedBank.toFixedHardware.layout.omegaSlots u ua lr j.v).mpr j.ok
  have sr := rung_read lad js
  have su := ladderRankBelow lad js
  obtain ⟨i,hi⟩ := IU4103.total P.index (ha.1 u ua s su)
  let nn : N M := ⟨i,(IU4103.typed P.index hi).2⟩
  have mapped : rungIndex P L r j = nn := by
    unfold rungIndex
    rw [sr]
    exact rank_index_read hi
  obtain ⟨eq,ok⟩ := active_read (P:=P) (r:=nn) hi
  exact ⟨sr.symm ▸ su,mapped.symm ▸ ok,mapped ▸ eq.trans sr.symm⟩

def High (P : RawPlan M) (L : M.obj) (u r j : N M) :=
  IU4102.le (rank P.I u) (rung L (rank P.I r) j)

theorem high_code (P : RawPlan M) (L : M.obj) {u r j : Γ → N M}
    (du : Num A u) (dr : Num A r) (dj : Num A j) :
    IU823FO.D A (fun x => High P L (u x) (r x) (j x)) := by
  let u := rank_code (V.const P.I) du
  let d := rung_value_code P L dr dj
  exact (u.mem d).or (u.eq d)

theorem high_exists {P : RawPlan M} {L : M.obj} (lad : IU4102.ladder M.omega P.a L)
    {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {u r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (ur : M.mem (rank P.I u) (rank P.I r)) : ∃ j, High P L u r j := by
  let t := rank P.I r
  let a := rank P.I u
  have tr := active_mem ar
  obtain ⟨f,hf⟩ := IU4103.total lad.1 ⟨.inl tr,lr⟩
  rcases lad.2 t f hf with id | ⟨g,_,cof⟩
  · have v := id.2 a ur
    have d := (diagram.toFixedBank.toFixedHardware.layout.omegaSlots t tr lr a).mp ⟨a,f,hf,v⟩
    let j : N M := ⟨a,d⟩
    have tj : rung L t j = a := rung_read lad ⟨f,hf,v⟩
    exact ⟨j,.inr tj.symm⟩
  · obtain ⟨i,s,vis,ss⟩ := cof a ur
    let j : N M := ⟨i,(IU4103.typed g vis).1⟩
    have rd : rung L t j = s := rung_read lad ⟨f,hf,vis⟩
    exact ⟨j,.inl (rd.symm ▸ ss)⟩

def firstRung (P : RawPlan M) (L : M.obj) (u r : N M) :=
  pick 0 (TraceP.Least (High P L u r))

theorem first_rung_code (P : RawPlan M) (L : M.obj) {u r : Γ → N M} (du : Num A u) (dr : Num A r) :
    Num A (fun x => firstRung P L (u x) (r x)) := by
  unfold firstRung TraceP.Least
  apply Num.pick
  let i := Num.norm (V.last A)
  apply IU823FO.D.and (high_code P L du.up dr.up i)
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt i.up).imp (high_code P L du.up.up dr.up.up j).neg

theorem first_rung_exact {P : RawPlan M} {L : M.obj} (lad : IU4102.ladder M.omega P.a L)
    {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {u r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (ur : M.mem (rank P.I u) (rank P.I r)) : TraceP.Least (High P L u r) (firstRung P L u r) := by
  obtain ⟨i,hi⟩ := TraceP.least_exists
    (high_code P L (Num.const u) (Num.const r) (Num.norm (V.root M)))
    (high_exists lad diagram ar lr ur)
  have e : firstRung P L u r = i :=
    pick_spec hi (fun _ h => anti (TraceP.Least.le h hi.1) (TraceP.Least.le hi h.1))
  exact e.symm ▸ hi

def dummyAt (P : RawPlan M) (B C E D : M.obj) (s : N M) :=
  symbolAt P B C E D s (cp (single s) 0)

def digit (P : RawPlan M) (L B C E D : M.obj) (u r a j : N M) :=
  if j = firstRung P L u r then liftAt P B C E D u (rungIndex P L r j) a
  else dummyAt P B C E D (rungIndex P L r j)

theorem digit_code (P : RawPlan M) (L B C E : M.obj) {D : Γ → M.obj} {u r a j : Γ → N M}
    (dD : V A D) (du : Num A u) (dr : Num A r) (da : Num A a) (dj : Num A j) :
    V A (fun x => digit P L B C E (D x) (u x) (r x) (a x) (j x)) := by
  let ds := rung_index_code P L dr dj
  exact V.ite (dj.eq (first_rung_code P L du dr)) (lift_at_code P B C E dD du ds da)
    (symbol_at_code P B C E dD ds ((single_code ds).cp (Num.const 0)))

/-- The literal infinite coordinate stream of one actual original limit
    marker, on its own original lambda ladder. Every output is in the
    original rung alphabet. The unique active slot can itself equal
    a dummy when the genuinely named letter was the same-rank dummy;
    the original owner tag is retained independently. -/
theorem actual_marker_stream {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {D : M.obj} {u r : N M} (au : active P u) (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (ur : M.mem (rank P.I u) (rank P.I r)) (a : N M) :
    ∃ F, IU4102.fam F (IU4102.el M.omega) ∧
      ∀ j : N M, read M F j.v = digit P L B C E D u r a j ∧
        M.mem (read M F j.v) (Alphabet P B C E D (rungIndex P L r j)) ∧
        (j < firstRung P L u r → ¬ High P L u r j) ∧
        (j = firstRung P L u r → ∃ H, IU4101.inj H ∧
          IU4102.val H (symbolAt P B C E D u a) (read M F j.v)) ∧
        (j ≠ firstRung P L u r → read M F j.v = dummyAt P B C E D (rungIndex P L r j)) := by
  let d := digit_code P L B C E (V.const D) (Num.const u) (Num.const r) (Num.const a) (Num.norm (V.root M))
  obtain ⟨F,gF,eF⟩ := graph_exact M.omega (P:=fun _ => True) d (fun _ _ => trivial)
  refine ⟨F,gF,fun j => ?_⟩
  have val := (eF j.v (digit P L B C E D u r a j)).mpr ⟨j.ok,by rw [asN_v]⟩
  have e := read_old gF val
  have r' := rung_actual ha lad diagram ar lr j
  have f := first_rung_exact lad diagram ar lr ur
  rw [e]
  refine ⟨rfl,?_,f.2 j,?_,?_⟩
  · by_cases h : j = firstRung P L u r
    · exact (alphabet_members P B C E D _ _).mpr
        ⟨liftName P u (rungIndex P L r j) a,by simp [digit,h,liftAt]⟩
    · exact (alphabet_members P B C E D _ _).mpr
        ⟨cp (single (rungIndex P L r j)) 0,by simp [digit,h,dummyAt]⟩
  · intro h
    have rel : IU4102.le (rank P.I u) (rank P.I (rungIndex P L r j)) := by
      rw [r'.2.2]
      exact h.symm ▸ f.1
    obtain ⟨H,_,inj,hr⟩ := actual_lift_graph ha au r'.2.1 rel (B:=B) (C:=C) (E:=E) (D:=D)
    refine ⟨H,inj,(hr _ _).mpr ⟨a,rfl,?_⟩⟩
    simp [digit,h]
  · intro h
    simp [digit,h]

/-- Same-owner marker coordinate readout retains the entire named
    source letter, via the canonical injective lift at its first rung. -/
theorem marker_coordinate_reflects {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {D : M.obj} {u r : N M} (au : active P u) (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (ur : M.mem (rank P.I u) (rank P.I r)) (a b : N M) :
    (∀ j, digit P L B C E D u r a j = digit P L B C E D u r b j) ↔
      symbolAt P B C E D u a = symbolAt P B C E D u b := by
  let j := firstRung P L u r
  have rv := rung_actual ha lad diagram ar lr j
  have t := first_rung_exact lad diagram ar lr ur
  have rel : IU4102.le (rank P.I u) (rank P.I (rungIndex P L r j)) := by
    rw [rv.2.2]
    exact t.1
  constructor
  · intro ac
    apply (lift_value_eq ha au rv.2.1 rel a b).mp
    simpa only [j,digit,ite_eq_left] using ac j
  · intro ac n
    by_cases e : n = j
    · subst n
      simpa only [j,digit,ite_eq_left] using (lift_value_eq ha au rv.2.1 rel a b).mpr ac
    · simp [j,digit,e]

end IU4101LimitMarkerDigits
