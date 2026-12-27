import IU4101MarkerLiftRoute

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries
open IU4101MarkerOwnership IU4101MarkerLiftRoute IU4101RawPayload IU4102.Native Classical
noncomputable section
namespace IU4101ParentWordLift
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 44000000
set_option maxRecDepth 14300
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- Append the first n noninitial owners of the canonical lift route.
    The source genealogy is retained verbatim; none of its earlier
    marker owners is collapsed or re-evaluated. -/
def carry (w route n : N M) :=
  iter w (fun i t => snoc t (look route (S i))) n

theorem carry_code {w route n : Γ → N M} (dw : Num A w) (dq : Num A route) (dn : Num A n) :
    Num A (fun t => carry (w t) (route t) (n t)) :=
  Num.iter (s:=fun x i t => snoc t (look (route x) (S i))) dw dn
    (snoc_code (Num.norm (V.last A.up)) (dq.up.up.look (Num.norm (V.last A)).up.s))

theorem carry_zero (w route : N M) : carry w route 0 = w :=
  iter_zero (s:=fun i t => snoc t (look route (S i))) _ (fun d t => snoc_code t ((Num.const route).look d.s))

theorem carry_succ (w route n : N M) :
    carry w route (S n) = snoc (carry w route n) (look route (S n)) :=
  iter_succ (s:=fun i t => snoc t (look route (S i))) _ (fun d t => snoc_code t ((Num.const route).look d.s)) n

theorem carry_legal {P : RawPlan M} {u r w route : N M}
    (hw : Legal P u w) (hq : Route P u r route) {n : N M} (hn : n < lo route) :
    Legal P (look route n) (carry w route n) := by
  let F (n : N M) := n < lo route → Legal P (look route n) (carry w route n)
  have fc : IU823FO.D (base M) (fun x => F (asN M x)) := by
    let n := Num.norm (V.root M)
    exact (n.lt (Num.const (lo route))).imp
      (legal_code P ((Num.const route).look n) (carry_code (Num.const w) (Num.const route) n))
  apply IU823FO.D.ind (r:=F) fc _ _ n hn
  · intro ok
    rw [carry_zero]
    change Legal P (origin route) w
    rwa [hq.start]
  · intro j ih qj
    rw [carry_succ]
    have prev := ih (IU823FO.trans (next _) qj)
    exact snoc_legal prev (hq.legal.ranks _ qj) (lift_step_mark (hq.chain _ qj))

theorem carry_origin {P : RawPlan M} {u r w route : N M} (hw : Legal P u w)
    (hq : Route P u r route) {n : N M} (hn : n < lo route) :
    origin (carry w route n) = origin w := by
  let F (n : N M) := n < lo route → origin (carry w route n) = origin w
  have fc : IU823FO.D (base M) (fun x => F (asN M x)) := by
    let n := Num.norm (V.root M)
    exact (n.lt (Num.const (lo route))).imp
      (((carry_code (Num.const w) (Num.const route) n).look (Num.const 0)).eq (Num.const (origin w)))
  apply IU823FO.D.ind (r:=F) fc _ _ n hn
  · intro _
    rw [carry_zero]
  · intro j ih hj
    have prev := IU823FO.trans (next _) hj
    rw [carry_succ,origin_snoc _ _ (carry_legal hw hq prev).nonempty]
    exact ih prev

theorem carry_same (w z route n : N M) :
    pathValue (carry w route n) = pathValue (carry z route n) ↔ pathValue w = pathValue z := by
  let F (n : N M) := pathValue (carry w route n) = pathValue (carry z route n) ↔ pathValue w = pathValue z
  have fc : IU823FO.D (base M) (fun x => F (asN M x)) := by
    let n := Num.norm (V.root M)
    let d := (path_value_code (carry_code (Num.const w) (Num.const route) n)).eq
      (path_value_code (carry_code (Num.const z) (Num.const route) n))
    let fixed := (V.const (A:=base M) (pathValue w)).eq (V.const (pathValue z))
    exact ((d.imp fixed).and (fixed.imp d)).congr (fun _ => iff_def.symm)
  apply IU823FO.D.ind (r:=F) fc _ _ n
  · unfold F
    rw [carry_zero,carry_zero]
  · intro j ih
    unfold F
    rw [carry_succ,carry_succ,snoc_path_eq]
    exact ih

theorem carry_agree (w q p n : N M) (look_agree : ∀ j : N M, j < n → look q (S j) = look p (S j)) :
    carry w q n = carry w p n := by
  let F (j : N M) := j ≤ n → carry w q j = carry w p j
  have fc : IU823FO.D (base M) (fun x => F (asN M x)) := by
    let j := Num.norm (V.root M)
    exact (j.le (Num.const n)).imp
      ((carry_code (Num.const w) (Num.const q) j).eq (carry_code (Num.const w) (Num.const p) j))
  apply IU823FO.D.ind (r:=F) fc _ _ n (.inl rfl)
  · intro _
    rw [carry_zero,carry_zero]
  · intro j ih hj
    have lt : j < n := hj.elim (fun e => e ▸ next j) (fun h => IU823FO.trans (next _) h)
    rw [carry_succ,carry_succ,ih (le_of_lt lt),look_agree _ lt]

theorem succ_lt_succ {j n : N M} (h : j < n) : S j < S n := by
  let F (n : N M) := ∀ j : N M, j < n → S j < S n
  have code : IU823FO.D (base M) (fun x => F (asN M x)) := by
    apply IU823FO.D.allN
    let j := Num.norm (V.last (base M))
    let n := Num.norm (V.root M)
    exact (j.lt n.up).imp (j.s.lt n.up.s)
  apply IU823FO.D.ind (r:=F) code _ _ n j h
  · intro k bad
    exact (lt0 k bad).elim
  · intro m ih k hk
    apply ltS.mpr
    rcases ltS.mp hk with e|lt
    · exact .inl (congrArg S e)
    · exact le_of_lt (ih k lt)

theorem carry_route_eq (w q p : N M) (qp : 0 < lo q) (e : pathValue q = pathValue p) :
    carry w q (pred (lo q)) = carry w p (pred (lo p)) := by
  obtain ⟨len,ls⟩ := path_eq.mp e
  rcases casesN (lo q) with h|⟨n,h⟩
  · exact (lt0 _ (h ▸ qp)).elim
  · have pn := len.symm.trans h
    rw [h,pn,pred_s]
    exact carry_agree _ _ _ _ (fun j hj => ls _ (h.symm ▸ succ_lt_succ hj))

def liftedSpine (P : RawPlan M) (u r a : N M) :=
  let w := lo (normName P u a)
  let q := chosenRoute P u r
  carry w q (pred (lo q))

def liftName (P : RawPlan M) (u r a : N M) :=
  cp (liftedSpine P u r a) (hi (normName P u a))

theorem lift_name_code (P : RawPlan M) {u r a : Γ → N M} (du : Num A u) (dr : Num A r) (da : Num A a) :
    Num A (fun t => liftName P (u t) (r t) (a t)) := by
  let w := norm_name_code P du da
  let q := chosen_route_code P du dr
  exact (carry_code w.lo q q.lo.pred).cp w.hi

def liftAt (P : RawPlan M) (B C E D : M.obj) (u r a : N M) :=
  symbolAt P B C E D r (liftName P u r a)

theorem lift_at_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {u r a : Γ → N M}
    (dD : V A D) (du : Num A u) (dr : Num A r) (da : Num A a) :
    V A (fun t => liftAt P B C E (D t) (u t) (r t) (a t)) :=
  symbol_at_code P B C E dD dr (lift_name_code P du dr da)

theorem lifted_legal {P : RawPlan M} (ha : IU4102.ord P.a) {u r : N M}
    (ua : active P u) (ra : active P r) (ur : IU4102.le (rank P.I u) (rank P.I r)) (a : N M) :
    Legal P r (liftedSpine P u r a) := by
  have h := chosen_route_valid P ha ua ra ur
  have h' := carry_legal (normalized_legal ua a) h (last_lt h.legal.nonempty)
  change Legal P (head (chosenRoute P u r)) (liftedSpine P u r a) at h'
  rwa [h.legal.ends] at h'

theorem lifted_origin {P : RawPlan M} (ha : IU4102.ord P.a) {u r : N M}
    (ua : active P u) (ra : active P r) (ur : IU4102.le (rank P.I u) (rank P.I r)) (a : N M) :
    origin (liftedSpine P u r a) = origin (lo (normName P u a)) :=
  let h := chosen_route_valid P ha ua ra ur
  carry_origin (normalized_legal ua a) h (last_lt h.legal.nonempty)

theorem lift_read {P : RawPlan M} (ha : IU4102.ord P.a) {B C E D : M.obj} {u r : N M}
    (ua : active P u) (ra : active P r) (ur : IU4102.le (rank P.I u) (rank P.I r)) (a : N M) :
    liftAt P B C E D u r a = M.ordered (pathValue (liftedSpine P u r a))
      (leafValue P B C E D (lo (normName P u a)) (hi (normName P u a))) := by
  unfold liftAt liftName
  rw [from_valid (lifted_legal ha ua ra ur a)]
  simp only [leafValue,lifted_origin ha ua ra ur a]

/-- The lift preserves all previous marker owners and reflects exact
    equality of the original alphabet elements. -/
theorem lift_value_eq {P : RawPlan M} (ha : IU4102.ord P.a) {B C E D : M.obj} {u r : N M}
    (ua : active P u) (ra : active P r) (ur : IU4102.le (rank P.I u) (rank P.I r)) (a b : N M) :
    liftAt P B C E D u r a = liftAt P B C E D u r b ↔
      symbolAt P B C E D u a = symbolAt P B C E D u b := by
  rw [lift_read ha ua ra ur,lift_read ha ua ra ur]
  unfold symbolAt fromName liftedSpine
  exact IU4101ParentedValueBank.ordered_eq.trans
    ((and_congr (carry_same _ _ _ _) Iff.rfl).trans IU4101ParentedValueBank.ordered_eq.symm)

def Lift {P : RawPlan M} (B C E D : M.obj) (u r : N M) (x y : M.obj) :=
  ∃ a : N M, x = symbolAt P B C E D u a ∧ y = liftAt P B C E D u r a

theorem lift_code (P : RawPlan M) (B C E : M.obj)
    {D x y : Γ → M.obj} {u r : Γ → N M}
    (dD : V A D) (dx : V A x) (dy : V A y) (du : Num A u) (dr : Num A r) :
    IU823FO.D A (fun t => Lift (P:=P) B C E (D t) (u t) (r t) (x t) (y t)) := by
  apply IU823FO.D.exN
  let a := Num.norm (V.last A)
  exact (dx.up.eq (symbol_at_code P B C E dD.up du.up a)).and
    (dy.up.eq (lift_at_code P B C E dD.up du.up dr.up a))

def liftObj (P : RawPlan M) (B C E D : M.obj) (u r : N M) (x : M.obj) :=
  pick M.empty (Lift (P:=P) B C E D u r x)

theorem lift_obj_code (P : RawPlan M) (B C E : M.obj)
    {D x : Γ → M.obj} {u r : Γ → N M}
    (dD : V A D) (dx : V A x) (du : Num A u) (dr : Num A r) :
    V A (fun a => liftObj P B C E (D a) (u a) (r a) (x a)) :=
  V.pick (V.const M.empty) (lift_code P B C E dD.up dx.up (V.last A) du.up dr.up)

theorem lift_obj_read {P : RawPlan M} (ha : IU4102.ord P.a) {B C E D x y : M.obj} {u r : N M}
    (ua : active P u) (ra : active P r) (ur : IU4102.le (rank P.I u) (rank P.I r))
    (h : Lift (P:=P) B C E D u r x y) : liftObj P B C E D u r x = y := by
  apply pick_spec h
  rintro z ⟨a,e,rfl⟩
  obtain ⟨b,f,rfl⟩ := h
  exact (lift_value_eq ha ua ra ur a b).mpr (e.symm.trans f)

theorem actual_lift_graph {P : RawPlan M} (ha : IU4102.ord P.a) {B C E D : M.obj}
    {u r : N M} (ua : active P u) (ra : active P r) (ur : IU4102.le (rank P.I u) (rank P.I r)) :
    ∃ F, IU4102.graph F (IU4102.el (Alphabet P B C E D u)) (IU4102.el (Alphabet P B C E D r)) ∧
      IU4101.inj F ∧ ∀ x y, IU4102.val F x y ↔ Lift (P:=P) B C E D u r x y := by
  have occ (x : M.obj) (h : M.mem x (Alphabet P B C E D u)) :
      ∃ y, Lift (P:=P) B C E D u r x y := by
    obtain ⟨a,e⟩ := (alphabet_members P B C E D u x).mp h
    exact ⟨_,a,e,rfl⟩
  obtain ⟨F,g,h⟩ := graph_exact (Alphabet P B C E D u) (P:=IU4102.el (Alphabet P B C E D r))
    (lift_obj_code P B C E (V.const D) (V.root M) (Num.const u) (Num.const r)) (fun x hx => by
      obtain ⟨y,⟨a,z,rfl⟩⟩ := occ x hx
      change M.mem (liftObj P B C E D u r x) (Alphabet P B C E D r)
      rw [lift_obj_read ha ua ra ur ⟨a,z,rfl⟩]
      exact (alphabet_members P B C E D r _).mpr ⟨liftName P u r a,rfl⟩)
  have read (x y : M.obj) : IU4102.val F x y ↔ Lift (P:=P) B C E D u r x y := by
    refine (h x y).trans ⟨?_,?_⟩
    · rintro ⟨hx,rfl⟩
      obtain ⟨y,m⟩ := occ _ hx
      exact (lift_obj_read ha ua ra ur m).symm ▸ m
    · rintro ⟨a,rfl,rfl⟩
      exact ⟨(alphabet_members P B C E D u _).mpr ⟨a,rfl⟩,
        (lift_obj_read ha ua ra ur ⟨a,rfl,rfl⟩).symm⟩
  refine ⟨F,g,?_ ,read⟩
  intro x y z hx hy
  obtain ⟨a,xa,za⟩ := (read _ _).mp hx
  obtain ⟨b,yb,zb⟩ := (read _ _).mp hy
  exact xa.trans (((lift_value_eq ha ua ra ur a b).mp (za.symm.trans zb)).trans yb.symm)

theorem carry_snoc_last (w q r : N M) (hp : 0 < lo q) :
    carry w (snoc q r) (pred (lo (snoc q r))) = snoc (carry w q (pred (lo q))) r := by
  have last := last_succ hp
  have eq := carry_agree w (snoc q r) q (pred (lo q)) (fun j hj => by
    rw [snoc_read_old _ _ (last ▸ succ_lt_succ hj)])
  rw [snoc_len,pred_s,←last,carry_succ,eq,last,snoc_read_last]

/-- The same-rank letter lift does not mark a letter. -/
theorem lift_identity {P : RawPlan M} (ha : IU4102.ord P.a) {B C E D : M.obj}
    {u : N M} (ua : active P u) (a : N M) :
    liftAt P B C E D u u a = symbolAt P B C E D u a := by
  have rel : IU4102.le (rank P.I u) (rank P.I u) := .inr rfl
  have route := chosen_route_valid P ha ua ua rel
  have spine : liftedSpine P u u a = lo (normName P u a) := by
    unfold liftedSpine
    rw [carry_route_eq _ _ _ route.legal.nonempty (chosen_identity P ha ua), single_len,
      show (1 : N M) = S 0 from rfl,pred_s,carry_zero]
  simp only [lift_read ha ua ua rel,spine,symbolAt,fromName]

/-- At a strict limit the canonical lift is the original owner's own marker,
    not an accidental marker of some intermediate lift. -/
theorem lift_limit {P : RawPlan M} (ha : IU4102.ord P.a) {B C E D : M.obj}
    {u r : N M} (ua : active P u) (ra : active P r) (lr : IU4102.lim (rank P.I r))
    (ur : M.mem (rank P.I u) (rank P.I r)) (a : N M) :
    liftAt P B C E D u r a = markAt P B C E D u r a := by
  have route := chosen_route_valid P ha ua ra (.inl ur)
  have sl := single_legal (P:=P) ua
  have spine : liftedSpine P u r a = snoc (lo (normName P u a)) r := by
    unfold liftedSpine
    rw [carry_route_eq _ _ _ route.legal.nonempty (chosen_limit P ha ua ra lr ur),
      carry_snoc_last _ _ _ sl.nonempty,single_len,show (1 : N M) = S 0 from rfl,pred_s,carry_zero]
  rw [lift_read ha ua ra (.inl ur),mark_read ua ra (.inr ⟨lr,ur⟩),spine]

/-- At a successor append the preceding lift's single marker. -/
theorem lift_successor {P : RawPlan M} (ha : IU4102.ord P.a) {B C E D : M.obj}
    {u s r : N M} (ua : active P u) (sa : active P s) (ra : active P r)
    (us : IU4102.le (rank P.I u) (rank P.I s)) (sr : IU4102.succ (rank P.I s) (rank P.I r))
    (a : N M) :
    liftAt P B C E D u r a = markAt P B C E D s r (liftName P u s a) := by
  have step : MarkStep P s r := .inl sr
  have sub : IU4102.le (rank P.I u) (rank P.I r) :=
    .inl (us.elim (fun h => (sr (rank P.I u)).mpr (.inl h)) (fun h => h ▸ step_below step))
  have q := chosen_route_valid P ha ua ra sub
  have p := chosen_route_valid P ha ua sa us
  have m : LiftStep P u s r := .inl ⟨sr,us⟩
  have spine : liftedSpine P u r a = snoc (liftedSpine P u s a) r := by
    unfold liftedSpine
    rw [carry_route_eq _ _ _ q.legal.nonempty (chosen_step P ha ua sa ra us sub m),
      carry_snoc_last _ _ _ p.legal.nonempty]
  have good : Legal P s (lo (liftName P u s a)) := by
    simpa only [liftName,lo_cp] using lifted_legal ha ua sa us a
  have e : normName P s (liftName P u s a) = liftName P u s a := by
    simp only [normName,good,ite_eq_left]
  rw [lift_read ha ua ra sub,mark_read sa ra step,e,spine]
  simp only [liftName,lo_cp,hi_cp,leafValue,lifted_origin ha ua sa us a]

/-- A finite word is an actual function on an internal natural ordinal;
    no transitivity or external finite enumeration of that ordinal is used. -/
def Word (D : M.obj) (n : N M) (w : M.obj) :=
  IU311Internal.On M n.v w ∧ ∀ i, M.mem i n.v → M.mem (IU823FO.read M w i) D

/-- This is the physical word calculation used for the lifted parent data,
    not a reconstruction of the parent's occurrence labels. -/
theorem actual_parent_word_lift {P : RawPlan M} (ha : IU4102.ord P.a) {B C E D : M.obj}
    {u r : N M} (ua : active P u) (ra : active P r)
    (ur : IU4102.le (rank P.I u) (rank P.I r)) :
    ∃ F, IU4102.graph F (IU4102.el (Alphabet P B C E D u)) (IU4102.el (Alphabet P B C E D r)) ∧
      IU4101.inj F ∧
      (∀ n w, Word (Alphabet P B C E D u) n w →
        Word (Alphabet P B C E D r) n (IU311Internal.act M F n.v w) ∧
        ∀ i, M.mem i n.v → Lift (P:=P) B C E D u r
          (IU823FO.read M w i) (IU823FO.read M (IU311Internal.act M F n.v w) i)) ∧
      ∀ n w z, Word (Alphabet P B C E D u) n w → Word (Alphabet P B C E D u) n z →
        (IU311Internal.act M F n.v w = IU311Internal.act M F n.v z ↔ w = z) := by
  obtain ⟨F,g,inj,rf⟩ := actual_lift_graph ha ua ra ur (B:=B) (C:=C) (E:=E) (D:=D)
  have atVal (n : N M) (w : M.obj) (h : Word (Alphabet P B C E D u) n w)
      (i : M.obj) (iOk : M.mem i n.v) :
      IU4102.val F (IU823FO.read M w i) (IU823FO.read M (IU311Internal.act M F n.v w) i) := by
    rw [(IU311Internal.act_spec F n.v w).2 i iOk]
    exact legal_read_old g (h.2 i iOk)
  refine ⟨F,g,inj,?_,?_⟩
  · intro n w h
    exact ⟨⟨(IU311Internal.act_spec F n.v w).1,
      fun i iOk => (IU4103.typed g (atVal n w h i iOk)).2⟩,
      fun i iOk => (rf _ _).mp (atVal n w h i iOk)⟩
  · intro n w z hw hz
    constructor
    · intro e
      apply IU311Internal.On.ext hw.1 hz.1
      intro i iOk
      have wv := atVal n w hw i iOk
      have zv := atVal n z hz i iOk
      rw [e] at wv
      exact inj _ _ _ wv zv
    · rintro rfl
      rfl

end IU4101ParentWordLift