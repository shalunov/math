import IU4101MarkerOwnership

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerOwnership IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries
open IU4101RawCoordinates IU4101RawPayload IU4102.Native Classical
noncomputable section
namespace IU4101MarkerLiftRoute
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 40000000
set_option maxRecDepth 13500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- A canonical lift from u to r proceeds through the ordinary
    predecessor at a successor. A limit r inserts its direct reserved
    marker (u,d), not a marker at a different earlier owner. -/
def LiftStep (P : RawPlan M) (u s r : N M) :=
  IU4102.succ (rank P.I s) (rank P.I r) ∧ IU4102.le (rank P.I u) (rank P.I s) ∨
    IU4102.lim (rank P.I r) ∧ s = u ∧ M.mem (rank P.I u) (rank P.I r)

theorem lift_step_code (P : RawPlan M) {u s r : Γ → N M} (du : Num A u) (ds : Num A s) (dr : Num A r) :
    IU823FO.D A (fun a => LiftStep P (u a) (s a) (r a)) := by
  let iu := rank_code (V.const P.I) du
  let is := rank_code (V.const P.I) ds
  let ir := rank_code (V.const P.I) dr
  exact ((succ_code is ir).and ((iu.mem is).or (iu.eq is))).or
    ((limit_code ir).and ((ds.eq du).and (iu.mem ir)))

theorem lift_step_mark {P : RawPlan M} {u s r : N M} (h : LiftStep P u s r) : MarkStep P s r := by
  rcases h with ⟨v,_⟩|⟨l,rfl,v⟩
  · exact .inl v
  · exact .inr ⟨l,v⟩

structure Route (P : RawPlan M) (u r w : N M) : Prop where
  legal : Legal P r w
  start : origin w = u
  chain : ∀ k : N M, S k < lo w → LiftStep P u (look w k) (look w (S k))

theorem route_code (P : RawPlan M) {u r w : Γ → N M}
    (du : Num A u) (dr : Num A r) (dw : Num A w) :
    IU823FO.D A (fun a => Route P (u a) (r a) (w a)) := by
  have h : IU823FO.D A (fun a => ∀ k : N M, S k < lo (w a) →
      LiftStep P (u a) (look (w a) k) (look (w a) (S k))) := by
    apply IU823FO.D.allN
    let k := Num.norm (V.last A)
    exact (k.s.lt dw.up.lo).imp (lift_step_code P du.up (dw.up.look k) (dw.up.look k.s))
  exact ((legal_code P dr dw).and (((dw.look (Num.const 0)).eq du).and h)).congr
    (fun a => ⟨fun ⟨x,y,z⟩ => ⟨x,y,z⟩,fun w => ⟨w.legal,w.start,w.chain⟩⟩)

theorem identity_route {P : RawPlan M} {u : N M} (ua : active P u) :
    Route P u u (single u) := by
  refine ⟨single_legal ua,single_read _,?_⟩
  intro k hk
  rw [single_len] at hk
  rcases ltS.mp hk with z|bad
  · exact (sn _ z).elim
  · exact (lt0 _ bad).elim

theorem extend_route {P : RawPlan M} {u s r w : N M} (h : Route P u s w)
    (ra : active P r) (sr : LiftStep P u s r) : Route P u r (snoc w r) := by
  refine ⟨snoc_legal h.legal ra (lift_step_mark sr),
    (origin_snoc _ _ h.legal.nonempty).trans h.start,?_⟩
  intro k hk
  rw [snoc_len] at hk
  rcases ltS.mp hk with e|lt
  · have k0 : k < lo w := e ▸ next k
    have ek : k = pred (lo w) := by rw [←e,pred_s]
    rw [snoc_read_old _ _ k0,e,snoc_read_last,ek]
    change LiftStep P u (head w) r
    rwa [h.legal.ends]
  · rw [snoc_read_old _ _ (IU823FO.trans (next k) lt),snoc_read_old _ _ lt]
    exact h.chain _ lt

theorem trim_route {P : RawPlan M} {u r w : N M} (h : Route P u r w)
    (long : 0 < pred (lo w)) :
    Route P u (head (trim w)) (trim w) ∧ LiftStep P u (head (trim w)) r := by
  have ⟨v,_⟩ := trim_legal h.legal long
  have before := last_lt h.legal.nonempty
  refine ⟨⟨v,(origin_trim _ long).trans h.start,?_⟩,?_⟩
  · intro k hk
    rw [trim_len] at hk
    rw [trim_read hk,trim_read (IU823FO.trans (next _) hk)]
    exact h.chain _ (IU823FO.trans hk before)
  · have length : 0 < lo (trim w) := by rwa [trim_len]
    have e : S (pred (lo (trim w))) = pred (lo w) := (last_succ length).trans (trim_len w)
    have t : pred (lo (trim w)) < pred (lo w) := by simpa only [trim_len] using last_lt length
    have h' := h.chain (pred (lo (trim w))) (e.symm ▸ before)
    rw [e] at h'
    unfold head at *
    rw [trim_read t,←h.legal.ends]
    exact h'

def Bad (P : RawPlan M) (u : N M) (x : M.obj) :=
  IU4102.le (rank P.I u) x ∧ ¬ ∃ w : N M, Route P u (rankIndex P x) w

theorem bad_code (P : RawPlan M) (u : N M) : IU823FO.D (base M) (Bad P u) := by
  let x := V.root M
  let b : V (base M) (fun _ => rank P.I u) := V.const _
  apply IU823FO.D.and ((b.mem x).or (b.eq x))
  apply IU823FO.D.neg
  apply IU823FO.D.exN
  let w := Num.norm (V.last (base M))
  exact route_code P (Num.const u) (rank_index_code P x.up) w

/-- At every actual higher ordinal, the specified backwards owner
    recursion has a literal internally finite route. Existence is
    by Separation and foundation on the original ordinal; the number
    of steps is the model's natural, not an externally bounded integer. -/
theorem route_exists (P : RawPlan M) (ha : IU4102.ord P.a) {u r : N M}
    (ua : active P u) (ra : active P r) (ur : IU4102.le (rank P.I u) (rank P.I r)) :
    ∃ w, Route P u r w := by
  let bad := IU311Internal.cut M P.a (Bad P u)
  have test (x : M.obj) : M.mem x bad ↔ M.mem x P.a ∧ Bad P u x :=
    IU311Internal.mem_cut _ (bad_code P u) x
  apply Classical.byContradiction
  intro absent
  have rbad : M.mem (rank P.I r) bad := (test _).mpr ⟨active_mem ra,ur,by
    rwa [rank_index_read (P:=P) ra]⟩
  have e : bad ≠ M.empty := fun eq => M.empty_spec _ (eq ▸ rbad)
  obtain ⟨x,xb,min⟩ := M.foundation bad e
  obtain ⟨xa,hx,no⟩ := (test x).mp xb
  obtain ⟨r',er,r'a⟩ := index_at P xa
  have ix : rankIndex P x = r' := by
    rw [←er]
    exact rank_index_read r'a
  apply no
  rw [ix]
  have memTo {s : M.obj} (sx : M.mem s x) (us : IU4102.le (rank P.I u) s) :
      ∃ w, Route P u (rankIndex P s) w := by
    apply Classical.byContradiction
    intro h
    exact min s sx ((test s).mpr ⟨ha.1 x xa s sx,us,h⟩)
  rcases hx with low|same
  · by_cases h : ∃ s, IU4102.succ s x
    · obtain ⟨s,sx⟩ := h
      have sx' : M.mem s x := (sx s).mpr (.inr rfl)
      have us := (sx (rank P.I u)).mp low
      obtain ⟨i,is,ia⟩ := index_at P (ha.1 x xa s sx')
      obtain ⟨w,hw⟩ := memTo sx' us
      have ii : rankIndex P s = i := by
        rw [←is]
        exact rank_index_read ia
      refine ⟨snoc w r',extend_route (ii ▸ hw) r'a (.inl ⟨?_,?_⟩)⟩
      · simpa only [is,er] using sx
      · have old : IU4102.le (rank P.I u) s := us
        simpa only [is] using old
    · have l : IU4102.lim x := ⟨fun z => z _ low,h⟩
      refine ⟨snoc (single u) r',extend_route (identity_route ua) r'a (.inr ⟨?_,rfl,?_⟩)⟩
      · exact er.symm ▸ l
      · exact er.symm ▸ low
  · have ea : IU4102.val P.I x r'.v := er ▸ (show IU4102.val P.I (rank P.I r') r'.v from r'a)
    have eb : IU4102.val P.I x u.v := same ▸ (show IU4102.val P.I (rank P.I u) u.v from ua)
    have e : r' = u := N.ext (IU4103.unique P.index ea eb)
    exact ⟨single u,e.symm ▸ identity_route ua⟩

def chosenRoute (P : RawPlan M) (u r : N M) :=
  pick 0 (TraceP.Least (Route P u r))

theorem chosen_route_code (P : RawPlan M) {u r : Γ → N M} (du : Num A u) (dr : Num A r) :
    Num A (fun a => chosenRoute P (u a) (r a)) := by
  unfold chosenRoute TraceP.Least
  apply Num.pick
  let k := Num.norm (V.last A)
  apply IU823FO.D.and (route_code P du.up dr.up k)
  apply IU823FO.D.allN
  let l := Num.norm (V.last A.up)
  exact (l.lt k.up).imp (route_code P du.up.up dr.up.up l).neg

theorem chosen_route_valid (P : RawPlan M) (ha : IU4102.ord P.a) {u r : N M}
    (ua : active P u) (ra : active P r) (ur : IU4102.le (rank P.I u) (rank P.I r)) :
    Route P u r (chosenRoute P u r) := by
  obtain ⟨w,hw⟩ := TraceP.least_exists
    (route_code P (Num.const u) (Num.const r) (Num.norm (V.root M))) (route_exists P ha ua ra ur)
  have eq : chosenRoute P u r = w := pick_spec hw (fun _ h =>
    anti (TraceP.Least.le h hw.1) (TraceP.Least.le hw h.1))
  exact eq.symm ▸ hw.1

theorem spine_increasing {P : RawPlan M} {r w : N M} (ha : IU4102.ord P.a)
    (h : Legal P r w) {i j : N M} (ij : i < j) (jw : j < lo w) :
    M.mem (rank P.I (look w i)) (rank P.I (look w j)) := by
  let F (j : N M) := ∀ i : N M, i < j → j < lo w →
    M.mem (rank P.I (look w i)) (rank P.I (look w j))
  have code : IU823FO.D (base M) (fun x => F (asN M x)) := by
    apply IU823FO.D.allN
    let i := Num.norm (V.last (base M))
    let j := (Num.norm (V.root M)).up
    let dw := Num.const (A:=(base M).up) w
    exact (i.lt j).imp ((j.lt dw.lo).imp
      ((rank_code (V.const P.I) (dw.look i)).mem (rank_code (V.const P.I) (dw.look j))))
  apply IU823FO.D.ind (r:=F) code _ _ j i ij jw
  · intro k h _
    exact (lt0 _ h).elim
  · intro k ih a ak kw
    have inc := step_below (h.next k kw)
    rcases ltS.mp ak with e|d
    · exact e.symm ▸ inc
    · have a0 := ih a d (IU823FO.trans (next k) kw)
      exact (ha.2 _ (active_mem (h.ranks _ kw))) _ inc _ a0

theorem length_long {w : N M} (pos : 0 < lo w) (ne : lo w ≠ 1) :
    0 < pred (lo w) := by
  rcases casesN (lo w) with bad|⟨m,e⟩
  · exact (lt0 _ (bad ▸ pos)).elim
  · rw [e,pred_s]
    rcases zero_le m with f|f
    · exact (ne (e.trans (congrArg S f.symm))).elim
    · exact f

theorem route_identity_shape {P : RawPlan M} (ha : IU4102.ord P.a) {u w : N M}
    (h : Route P u u w) : pathValue w = pathValue (single u) := by
  have e : lo w = 1 := by
    apply Classical.byContradiction
    intro ne
    have m := spine_increasing ha h.legal (length_long h.legal.nonempty ne) (last_lt h.legal.nonempty)
    change M.mem (rank P.I (origin w)) (rank P.I (head w)) at m
    rw [h.start,h.legal.ends] at m
    exact IU4101.irref P.H _ m
  exact (shape_single h.legal e).1

theorem nonidentity_long {P : RawPlan M} {u r w : N M} (h : Route P u r w)
    (ne : r ≠ u) : 0 < pred (lo w) := by
  apply length_long h.legal.nonempty
  intro e
  exact ne ((shape_single h.legal e).2.symm.trans h.start)

theorem unique_lift_owner {P : RawPlan M} {u a b r : N M}
    (aa : active P a) (ba : active P b) (x : LiftStep P u a r) (y : LiftStep P u b r) : a = b := by
  rcases x with ⟨sx,_⟩|⟨lu,e,_⟩ <;> rcases y with ⟨sy,_⟩|⟨lv,f,_⟩
  · have k := IU4101.succUniq P.H sx sy
    have x : IU4102.val P.I (rank P.I a) a.v := aa
    have y : IU4102.val P.I (rank P.I a) b.v := k.symm ▸ (show IU4102.val P.I (rank P.I b) b.v from ba)
    exact N.ext (IU4103.unique P.index x y)
  · exact (lv.2 ⟨_,sx⟩).elim
  · exact (lu.2 ⟨_,sy⟩).elim
  · exact e.trans f.symm

def BadUnique (P : RawPlan M) (u : N M) (x : M.obj) :=
  ∃ w z : N M, Route P u (rankIndex P x) w ∧ Route P u (rankIndex P x) z ∧ pathValue w ≠ pathValue z

theorem bad_unique_code (P : RawPlan M) (u : N M) : IU823FO.D (base M) (BadUnique P u) := by
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  let w := (Num.norm (V.last (base M))).up
  let z := Num.norm (V.last (base M).up)
  let r := rank_index_code P (V.root M).up.up
  exact (route_code P (Num.const u) r w).and
    ((route_code P (Num.const u) r z).and (((path_value_code w).eq (path_value_code z)).neg))

/-- Canonical routes are unique as the underlying internally finite
    ordinal word. Numerical packing multiplicities are irrelevant. -/
theorem unique_route (P : RawPlan M) (ha : IU4102.ord P.a) {u r w z : N M}
    (h : Route P u r w) (k : Route P u r z) :
    pathValue w = pathValue z := by
  let bad := IU311Internal.cut M P.a (BadUnique P u)
  have test (x : M.obj) : M.mem x bad ↔ M.mem x P.a ∧ BadUnique P u x :=
    IU311Internal.mem_cut _ (bad_unique_code P u) x
  have ra := owner_active h.legal
  apply Classical.byContradiction
  intro diff
  have rbad : M.mem (rank P.I r) bad := (test _).mpr ⟨active_mem ra,by
    unfold BadUnique
    rw [rank_index_read (P:=P) ra]
    exact ⟨w,z,h,k,diff⟩⟩
  obtain ⟨x,xb,min⟩ := M.foundation bad (fun eq => M.empty_spec _ (eq ▸ rbad))
  obtain ⟨xa,w',z',lw,lz,no⟩ := (test _).mp xb
  let s := rankIndex P x
  have old := legal_read_old P.index xa
  let n : N M := ⟨_,(IU4103.typed P.index old).2⟩
  have eqn : s = n := asN_v n
  have sv : IU4102.val P.I x s.v := eqn.symm ▸ old
  have sr : rank P.I s = x := rank_spec P.one sv
  by_cases eq : s = u
  · have we : Route P u s w' := lw
    have ze : Route P u s z' := lz
    exact no ((route_identity_shape ha (eq ▸ we)).trans (route_identity_shape ha (eq ▸ ze)).symm)
  · obtain ⟨w'',sw⟩ := trim_route lw (nonidentity_long lw eq)
    obtain ⟨z'',sz⟩ := trim_route lz (nonidentity_long lz eq)
    have al := owner_active w''.legal
    have ar := owner_active z''.legal
    have owners := unique_lift_owner al ar sw sz
    let p := head (trim w')
    have px : M.mem (rank P.I p) x := sr ▸ step_below (lift_step_mark sw)
    have pv : active P p := al
    have pi := rank_index_read (P:=P) pv
    have showEq : pathValue (trim w') = pathValue (trim z') := by
      apply Classical.byContradiction
      intro different
      apply min (rank P.I p) px
      refine (test _).mpr ⟨ha.1 x xa _ px,?_⟩
      unfold BadUnique
      rw [pi]
      have zroute : Route P u (head (trim w')) (trim z') := owners.symm ▸ z''
      exact ⟨trim w',trim z',w'',zroute,different⟩
    exact no ((trim_snoc_path lw.legal).symm.trans
      ((snoc_path_eq.mpr showEq).trans (trim_snoc_path lz.legal)))

theorem chosen_identity (P : RawPlan M) (ha : IU4102.ord P.a) {u : N M} (ua : active P u) :
    pathValue (chosenRoute P u u) = pathValue (single u) :=
  route_identity_shape ha (chosen_route_valid P ha ua ua (.inr rfl))

theorem chosen_step (P : RawPlan M) (ha : IU4102.ord P.a) {u s r : N M}
    (ua : active P u) (sa : active P s) (ra : active P r)
    (us : IU4102.le (rank P.I u) (rank P.I s)) (ur : IU4102.le (rank P.I u) (rank P.I r))
    (hop : LiftStep P u s r) :
    pathValue (chosenRoute P u r) = pathValue (snoc (chosenRoute P u s) r) :=
  unique_route P ha (chosen_route_valid P ha ua ra ur)
    (extend_route (chosen_route_valid P ha ua sa us) ra hop)

theorem chosen_limit (P : RawPlan M) (ha : IU4102.ord P.a) {u r : N M}
    (ua : active P u) (ra : active P r) (lr : IU4102.lim (rank P.I r))
    (ur : M.mem (rank P.I u) (rank P.I r)) :
    pathValue (chosenRoute P u r) = pathValue (snoc (single u) r) :=
  unique_route P ha (chosen_route_valid P ha ua ra (.inl ur))
    (extend_route (identity_route ua) ra (.inr ⟨lr,rfl,ur⟩))

end IU4101MarkerLiftRoute