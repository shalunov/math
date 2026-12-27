import IU4101LimitActualDigits
import IU4101ActualSuccessorNOR

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries IU4101MarkerOwnership
open IU4101LimitActualDigits IU4101ParentWordLift IU4101OrdinalWords IU4101RawPayload IU4101LimitLocation
open IU4101ActualSuccessorNOR IU4101UniformRankEquations IU4102.Native Classical
noncomputable section
namespace IU4101SuccessorDigits
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 70000000
set_option maxRecDepth 16000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def actualName (u j : N M) := cp (single u) (S j)
theorem actual_name_code {u j : Γ → N M} (du : Num A u) (dj : Num A j) :
    Num A (fun x => actualName (u x) (j x)) := (single_code du).cp dj.s

/-- The true original lower-value membership bit. No synthetic neighbor
    gets counted for a marker or dummy of the lower alphabet. -/
def MemberRead (P : RawPlan M) (B C E D : M.obj) (s r a : N M) (t : M.obj) :=
  ∃ k : N M, M.mem k.v (rawPath (rank P.I r) D a) ∧ t = ActualRoot P B C E D s k

theorem member_read_code (P : RawPlan M) (B C E : M.obj)
    {D t : Γ → M.obj} {s r a : Γ → N M} (dD : V A D) (dt : V A t)
    (ds : Num A s) (dr : Num A r) (da : Num A a) :
    IU823FO.D A (fun x => MemberRead P B C E (D x) (s x) (r x) (a x) (t x)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  let z := ((dD.up.rd (rank_code (V.const P.I) dr.up)).rd da.up.v)
  let c := rank_code (V.const P.I) ds.up
  let root := (path_value_code (single_code ds.up)).ord
    ((Num.const (1 : N M)).v.ord
      (IU4101LimitRungClasses.class_at_code C E c (IU4101LimitRungClasses.evaluated_code B c dD.up k)))
  exact (k.v.mem z).and (dt.up.eq root)

/-- The parent bit reads the nominal physical plane, followed by the
    reserved canonical lift on the genuine earlier alphabet. -/
def ParentRead (P : RawPlan M) (B C E D Z : M.obj) (s a : N M) (t : M.obj) :=
  ∃ u i : N M, active P u ∧ ParentCoord Z a.v (rank P.I u) i.v ∧
    t = liftAt P B C E D u s (actualName u i)

theorem parent_read_code (P : RawPlan M) (B C E : M.obj)
    {D Z t : Γ → M.obj} {s a : Γ → N M} (dD : V A D) (dZ : V A Z) (dt : V A t)
    (ds : Num A s) (da : Num A a) :
    IU823FO.D A (fun x => ParentRead P B C E (D x) (Z x) (s x) (a x) (t x)) := by
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  let u := (Num.norm (V.last A)).up
  let i := Num.norm (V.last A.up)
  exact (active_code P u).and
    ((phys_parent_code dZ.up.up da.up.up.v (rank_code (V.const P.I) u) i.v).and
      (dt.up.up.eq (lift_at_code P B C E dD.up.up u ds.up.up (actual_name_code u i))))

/-- The printed numerical two-bit digit: double membership plus parent. -/
def rhoBits (mem parent : Prop) [Decidable mem] [Decidable parent] : N M :=
  if mem then (if parent then S (S 1) else S 1) else (if parent then 1 else 0)

def actualRho (P : RawPlan M) (B C E D Z : M.obj) (s r a : N M) (t : M.obj) : N M :=
  rhoBits (MemberRead P B C E D s r a t) (ParentRead P B C E D Z s a t)

theorem actual_rho_code (P : RawPlan M) (B C E : M.obj)
    {D Z t : Γ → M.obj} {s r a : Γ → N M} (dD : V A D) (dZ : V A Z) (dt : V A t)
    (ds : Num A s) (dr : Num A r) (da : Num A a) :
    Num A (fun x => actualRho P B C E (D x) (Z x) (s x) (r x) (a x) (t x)) :=
  let p := parent_read_code P B C E dD dZ dt ds da
  Num.cond (member_read_code P B C E dD dt ds dr da)
    (Num.cond p (Num.const (S (S 1))) (Num.const (S 1))) (Num.cond p (Num.const 1) (Num.const 0))

theorem rho_bits_eq (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    (rhoBits (M:=M) a b = rhoBits (M:=M) c d) ↔ (a ↔ c) ∧ (b ↔ d) := by
  have one : (1 : N M) ≠ 0 := nz
  have two : S (1 : N M) ≠ 1 := (ne_of_lt (next _)).symm
  have three : S (S (1 : N M)) ≠ S 1 := (ne_of_lt (next _)).symm
  have big : S (S (1 : N M)) ≠ 1 := (ne_of_lt (IU823FO.trans (next _) (next _))).symm
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;>
    simp_all [rhoBits,sn,Ne.symm one,Ne.symm two,Ne.symm three,Ne.symm big,Ne.symm (sn (1 : N M)),Ne.symm (sn (S (1 : N M)))]

/-- The canonical lift never reassigns a lifted bare actual letter's
    earlier ordinal owner, through either limit or successor steps. -/
theorem actual_lift_owner {P : RawPlan M} (ha : IU4102.ord P.a) {B C E D : M.obj}
    {u v s : N M} (ua : active P u) (va : active P v) (sa : active P s)
    (us : IU4102.le (rank P.I u) (rank P.I s)) (vs : IU4102.le (rank P.I v) (rank P.I s))
    (i j : N M)
    (e : liftAt P B C E D u s (actualName u i) = liftAt P B C E D v s (actualName v j)) : u = v := by
  have eu := (lifted_legal ha ua sa us (actualName u i)).nonempty
  have ev := (lifted_legal ha va sa vs (actualName v j)).nonempty
  rw [lift_read ha ua sa us,lift_read ha va sa vs] at e
  have ori := equal_path_origin eu ev (op_inj e).1
  rw [lifted_origin ha ua sa us,lifted_origin ha va sa vs] at ori
  have nu : normName P u (actualName u i) = actualName u i := by
    have l : Legal P u (lo (actualName u i)) := by simpa only [actualName,lo_cp] using single_legal ua
    exact ite_eq_left l
  have nv : normName P v (actualName v j) = actualName v j := by
    have l : Legal P v (lo (actualName v j)) := by simpa only [actualName,lo_cp] using single_legal va
    exact ite_eq_left l
  rw [nu,nv] at ori
  simpa only [actualName,lo_cp,origin,single_read] using ori

theorem actual_root_of_name {P : RawPlan M} {B C E D : M.obj} {u : N M} (ua : active P u) (i : N M) :
    symbolAt P B C E D u (actualName u i) = ActualRoot P B C E D u i := actual_is_root ua i

theorem parent_read_unique {P : RawPlan M} {B C E D Z : M.obj}
    {s a : N M} (pl : ParentPlan M.omega (rank P.I s) Z)
    (x y : M.obj) (hx : ParentRead P B C E D Z s a x) (hy : ParentRead P B C E D Z s a y) : x = y := by
  obtain ⟨u,i,ua,up,eq⟩ := hx
  obtain ⟨v,j,va,vp,eq'⟩ := hy
  obtain ⟨same,slot⟩ := pl.unique _ _ _ _ _ up vp
  have n : u = v := N.ext (IU4103.unique P.index (same ▸ ua) va)
  have c : i = j := N.ext slot
  rw [n,c] at eq
  exact eq.trans eq'.symm


/-- Raw successor neighbors agree on actual lower classes exactly
    when the original two directional lower match tests both hold. -/
theorem member_read_matches {P : RawPlan M} {L C E Q W T A₀ G K M' B F' S Y p D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r a b : N M} (sa : active P s) :
    (∀ x, M.mem x (Alphabet P B C E D s) →
      (MemberRead P B C E D s r a x ↔ MemberRead P B C E D s r b x)) ↔
    Forward B E (rank P.I s) D (rawPath (rank P.I r) D a) (rawPath (rank P.I r) D b) ∧
    Forward B E (rank P.I s) D (rawPath (rank P.I r) D b) (rawPath (rank P.I r) D a) := by
  have comp (i j : N M) : ActualRoot P B C E D s i = ActualRoot P B C E D s j ↔
      Eqv B E (rank P.I s) D i j :=
    actual_root_eq.trans (class_eqv diagram tw lad ha (active_mem sa) dx i j)
  have low (i : N M) : M.mem (ActualRoot P B C E D s i) (Alphabet P B C E D s) := actual_root sa i
  constructor
  · intro mem
    constructor
    · intro i hi
      obtain ⟨j,hj,rel⟩ := (mem _ (low i)).mp ⟨i,hi,rfl⟩
      exact ⟨j,hj,(comp i j).mp rel⟩
    · intro i hi
      obtain ⟨j,hj,rel⟩ := (mem _ (low i)).mpr ⟨i,hi,rfl⟩
      exact ⟨j,hj,(comp i j).mp rel⟩
  · rintro ⟨ab,ba⟩ x _
    constructor
    · rintro ⟨i,hi,e⟩
      obtain ⟨j,hj,h⟩ := ab i hi
      exact ⟨j,hj,e.trans ((comp i j).mpr h)⟩
    · rintro ⟨i,hi,e⟩
      obtain ⟨j,hj,h⟩ := ba i hi
      exact ⟨j,hj,e.trans ((comp i j).mpr h)⟩

theorem parent_read_domain {P : RawPlan M} {B C E D Z : M.obj}
    {s a : N M} (x : M.obj)
    (h : ParentRead P B C E D Z s a x) :
    M.mem x (Alphabet P B C E D s) := by
  obtain ⟨u,i,_,_,eq⟩ := h
  exact (alphabet_members P B C E D s _).mpr ⟨liftName P u s (actualName u i),eq⟩


theorem parent_index_actual {P : RawPlan M} (ha : IU4102.ord P.a) {Z : M.obj} {s a : N M}
    (sa : active P s) (pl : ParentPlan M.omega (rank P.I s) Z) {x v : M.obj}
    (h : ParentCoord Z a.v x v) :
    ∃ u i : N M, active P u ∧ rank P.I u = x ∧ i.v = v ∧ ParentCoord Z a.v (rank P.I u) i.v := by
  obtain ⟨_,u,vi⟩ := pl.typed _ _ _ h
  have pa := active_mem sa
  have xIn : M.mem x P.a := u.elim (fun e => ha.1 _ pa _ e) (fun e => e.symm ▸ pa)
  obtain ⟨u,eq,ok⟩ := index_at P xIn
  let i : N M := ⟨v,vi⟩
  exact ⟨u,i,ok,eq,rfl,eq.symm ▸ h⟩

/-- Reflecting parent bits is not a same-rank assumption. In the
    reverse direction the native reserved lift recovers the actual
    earlier-rank owner, then the original class of that actual parent. -/
theorem parent_read_matches {P : RawPlan M} {L C E Q W T A₀ G K M' B F' S Y p D Z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s a b : N M} (sa : active P s)
    (pl : ParentPlan M.omega (rank P.I s) Z) :
    (∀ x, M.mem x (Alphabet P B C E D s) →
      (ParentRead P B C E D Z s a x ↔ ParentRead P B C E D Z s b x)) ↔ ParentTest B E Z D a b := by
  have comp {u : N M} (ua : active P u) (i j : N M) :
      symbolAt P B C E D u (actualName u i) = symbolAt P B C E D u (actualName u j) ↔
        Eqv B E (rank P.I u) D i j := by
    rw [actual_root_of_name ua,actual_root_of_name ua,actual_root_eq]
    exact class_eqv diagram tw lad ha (active_mem ua) dx i j
  have someParent (v : N M) (h : ∃ r n, ParentCoord Z v.v r n) :
      ∃ x, ParentRead P B C E D Z s v x := by
    obtain ⟨r,n,hn⟩ := h
    obtain ⟨u,i,ua,_,_,h'⟩ := parent_index_actual ha sa pl hn
    exact ⟨_,u,i,ua,h',rfl⟩
  constructor
  · intro agree
    by_cases ap : ∃ r n, ParentCoord Z a.v r n
    · obtain ⟨t,ar⟩ := someParent a ap
      have br := (agree _ (parent_read_domain _ ar)).mp ar
      obtain ⟨u,i,ua,up,uE⟩ := ar
      obtain ⟨v,j,va,vp,vE⟩ := br
      have us := (pl.typed _ _ _ up).2.1
      have vs := (pl.typed _ _ _ vp).2.1
      have uv := actual_lift_owner ha ua va sa us vs i j (uE.symm.trans vE)
      subst v
      refine .inr ⟨rank P.I u,i,j,up,vp,?_⟩
      exact (comp ua i j).mp ((lift_value_eq ha ua sa us _ _).mp (uE.symm.trans vE))
    · refine .inl ⟨ap,fun bp => ?_⟩
      obtain ⟨t,br⟩ := someParent b bp
      obtain ⟨u,i,_,up,_⟩ := (agree _ (parent_read_domain _ br)).mpr br
      exact ap ⟨rank P.I u,i.v,up⟩
  · rintro (⟨ap,bp⟩|⟨r,i,j,up,vp,e⟩) t _
    · constructor
      · rintro ⟨u,i,_,pp,_⟩
        exact (ap ⟨rank P.I u,i.v,pp⟩).elim
      · rintro ⟨u,i,_,pp,_⟩
        exact (bp ⟨rank P.I u,i.v,pp⟩).elim
    · obtain ⟨u,k,ua,ur,ki,uP⟩ := parent_index_actual ha sa pl up
      have e' : k = i := N.ext ki
      subst k
      have us := (pl.typed _ _ _ uP).2.1
      have vP : ParentCoord Z b.v (rank P.I u) j.v := ur.symm ▸ vp
      have uv := (lift_value_eq ha ua sa us _ _).mpr ((comp ua i j).mpr (ur.symm ▸ e))
      let v := liftAt P B C E D u s (actualName u i)
      have va : ParentRead P B C E D Z s a v := ⟨u,i,ua,uP,rfl⟩
      have vb : ParentRead P B C E D Z s b v := ⟨u,j,ua,vP,uv⟩
      exact ⟨fun h => (parent_read_unique pl t v h va).symm ▸ vb,
        fun h => (parent_read_unique pl t v h vb).symm ▸ va⟩

/-- Exact successor actual-letter readout on its true whole lower
    alphabet. Equivalent raw slots are merely alternate names for
    the same rho function; inequivalent actual slots disagree. -/
theorem actual_rho_kernel {P : RawPlan M} {L C E Q W T A₀ G K M' B F' S Y p D Z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r a b : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (plane : IU4102.val T (rank P.I r) Z) :
    (∀ x, M.mem x (Alphabet P B C E D s) →
      actualRho P B C E D Z s r a x = actualRho P B C E D Z s r b x) ↔
    ActualRoot P B C E D r a = ActualRoot P B C E D r b := by
  have pl := diagram.toFixedBank.toFixedHardware.layout.plan _ _ _ plane sr
  rw [actual_root_eq,class_eqv diagram tw lad ha (active_mem ra) dx,
    actual_successor_eq diagram tw lad ha (active_mem sa) (active_mem ra) sr dx plane]
  have lm := member_read_matches diagram tw lad ha dx (r:=r) (a:=a) (b:=b) sa
  have pp := parent_read_matches diagram tw lad ha dx (a:=a) (b:=b) sa pl
  constructor
  · intro eq
    refine ⟨(lm.mp ?_).1,(lm.mp ?_).2,pp.mp ?_⟩
    · intro x hx
      exact ((rho_bits_eq _ _ _ _).mp (eq x hx)).1
    · intro x hx
      exact ((rho_bits_eq _ _ _ _).mp (eq x hx)).1
    · intro x hx
      exact ((rho_bits_eq _ _ _ _).mp (eq x hx)).2
  · rintro ⟨ab,ba,parent⟩ x hx
    exact (rho_bits_eq _ _ _ _).mpr ⟨lm.mpr ⟨ab,ba⟩ x hx,pp.mpr parent x hx⟩

end IU4101SuccessorDigits
