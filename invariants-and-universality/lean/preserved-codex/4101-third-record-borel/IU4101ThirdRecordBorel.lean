import IU4101ThirdSymbolBorel

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101NumericBorel IU4101SignedBasis
open IU4101ThirdPrefixCircuit IU4101ThirdPrefixNames IU4101ThirdAlphabet IU4101ThirdRecords
open IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRecords IU4101PackedEquality
open IU4101TopExtensional IU4101ChartLift IU4101ThirdSymbolBorel Classical
noncomputable section
namespace IU4101ThirdRecordBorel
universe u
variable {M : Model.{u}} {C R : M.obj}
set_option maxHeartbeats 28000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem upper2_eq_iff (z i j x : M.obj) (a b : N M) :
    upperWord2 z i j x a = upperWord2 z i j x b ↔ lo a = lo b ∧
      ∀ k : N M, k < lo a → symbol2At z i j x (look a k) = symbol2At z i j x (look b k) := by
  refine ⟨fun eq => ⟨upper2_length eq,fun _ hk => upper2_read_eq eq hk⟩,?_⟩
  rintro ⟨l,eq⟩
  apply IU311Internal.On.ext (l ▸ (upper2_spec z i j x a).1.1) (upper2_spec z i j x b).1.1
  intro n bn
  let k : N M := ⟨n,IU311Internal.bounded_nat (lo b) n bn⟩
  have ka : k < lo a := l.symm ▸ bn
  rw [(upper2_spec z i j x a).2 n ka,(upper2_spec z i j x b).2 n bn,show asN M n = k from asN_v k]
  exact eq k ka

theorem triples2_eq_iff (z i j x : M.obj) (a b : N M) :
    tripleWord2 z i j x a = tripleWord2 z i j x b ↔ lo a = lo b ∧
      ∀ k : N M, k < lo a → triple2At z i j x (look a k) = triple2At z i j x (look b k) := by
  refine ⟨fun eq => ⟨triples2_length eq,fun _ hk => triples2_read_eq eq hk⟩,?_⟩
  rintro ⟨l,eq⟩
  apply IU311Internal.On.ext (l ▸ (triple_word2_spec z i j x a).1.1) (triple_word2_spec z i j x b).1.1
  intro n bn
  let k : N M := ⟨n,IU311Internal.bounded_nat (lo b) n bn⟩
  have ka : k < lo a := l.symm ▸ bn
  rw [(triple_word2_spec z i j x a).2 n ka,(triple_word2_spec z i j x b).2 n bn,show asN M n = k from asN_v k]
  exact eq k ka

theorem triple2_eq (z i j x : M.obj) (a b : N M) :
    triple2At z i j x a = triple2At z i j x b ↔
      symbol2At z i j x (markerName (lo a)) = symbol2At z i j x (markerName (lo b)) ∧
      lo (hi a) = lo (hi b) ∧ upperWord2 z i j x (hi (hi a)) = upperWord2 z i j x (hi (hi b)) := by
  have marker (a : N M) : symbol2At z i j x (markerName a) = markerSymbol (symbolAt z i x a) := by
    simp [markerName,symbol2At,sn,pred_s,lo_cp,hi_cp]
  rw [marker,marker]
  unfold triple2At
  constructor
  · intro e
    obtain ⟨n,m⟩ := op_inj e
    obtain ⟨q,r⟩ := op_inj m
    exact ⟨congrArg markerSymbol n,N.ext q,r⟩
  · rintro ⟨h,q,r⟩
    rw [(op_inj h).2,q,r]

theorem packed2_eq (z i j x : M.obj) (a b : N M) :
    packed2 z i j x a = packed2 z i j x b ↔
      Shape a b ∧ Readings (fun a b => symbol2At z i j x a = symbol2At z i j x b) a b := by
  have core : packed2 z i j x a = packed2 z i j x b ↔
      lo a = lo b ∧ upperWord2 z i j x (main a) = upperWord2 z i j x (main b) ∧
        tripleWord2 z i j x (triples a) = tripleWord2 z i j x (triples b) := by
    constructor
    · intro e
      obtain ⟨l,w⟩ := op_inj e
      exact ⟨N.ext l,(op_inj w).1,(op_inj w).2⟩
    · rintro ⟨l,w,t⟩
      unfold packed2
      change M.ordered (lo a).v (M.ordered (upperWord2 z i j x (main a)) (tripleWord2 z i j x (triples a))) =
        M.ordered (lo b).v (M.ordered (upperWord2 z i j x (main b)) (tripleWord2 z i j x (triples b)))
      rw [l,w,t]
  rw [core,upper2_eq_iff,triples2_eq_iff]
  constructor
  · rintro ⟨m,⟨nl,rd⟩,⟨tl,t⟩⟩
    refine ⟨⟨m,nl,tl,fun k kh => ?_⟩,⟨rd,fun k kh => ?_⟩⟩
    · have e := (triple2_eq z i j x _ _).mp (t k kh)
      exact ⟨e.2.1,((upper2_eq_iff z i j x _ _).mp e.2.2).1⟩
    · have e := (triple2_eq z i j x _ _).mp (t k kh)
      exact ⟨e.1,((upper2_eq_iff z i j x _ _).mp e.2.2).2⟩
  · rintro ⟨⟨m,nl,tl,sh⟩,⟨rd,t⟩⟩
    exact ⟨m,⟨nl,rd⟩,tl,fun k kh =>
      (triple2_eq z i j x _ _).mpr ⟨(t k kh).1,(sh k kh).1,
        (upper2_eq_iff z i j x _ _).mpr ⟨(sh k kh).2,(t k kh).2⟩⟩⟩

theorem valid2_keys (z i j x : M.obj) (a : N M) :
    Valid2 z i j x a ↔ ∀ b c : N M, b < lo (triples a) → c < lo (triples a) → b ≠ c →
      symbolAt z i x (lo (look (triples a) b)) ≠ symbolAt z i x (lo (look (triples a) c)) := by
  unfold Valid2 KeyDistinct
  have rd (k : N M) (h : k < lo (triples a)) :
      key (read M (tripleWord2 z i j x (triples a)) k.v) = symbolAt z i x (lo (look (triples a) k)) := by
    rw [(triple_word2_spec z i j x _).2 _ h,asN_v]
    exact IU311Internal.firstCode_exact M _ _
  constructor
  · intro h b c hb hc ne eq
    exact ne (h b c hb hc ((rd b hb).trans (eq.trans (rd c hc).symm)))
  · intro h b c hb hc eq
    exact Classical.byContradiction (fun ne => h b c hb hc ne ((rd b hb).symm.trans (eq.trans (rd c hc))))

theorem actual_packed2_equality (P : RawPlan M) (basis : Refined P C R)
    {z i j : M.obj} (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j) :
    Presented R P.X (fun x q => packed2 z i j x (lo q) = packed2 z i j x (hi q)) := by
  have eq := top_symbol_presented P basis za ia ja zv si sj
  let m := fun q : N M => cp (look (main (lo (lo q))) (hi q)) (look (main (hi (lo q))) (hi q))
  let t := fun q : N M => cp (tk (lo (lo q)) (hi q)) (tk (hi (lo q)) (hi q))
  let w := fun q : N M => cp (look (tw (lo (lo q)) (lo (hi q))) (hi (hi q)))
    (look (tw (hi (lo q)) (lo (hi q))) (hi (hi q)))
  have a := (eq.pull (f:=m) (fun q => (q.lo.lo.hi.lo.look q.hi).cp (q.lo.hi.hi.lo.look q.hi))).all_where
    (Rel:=fun a q => a = lo q ∧ hi q < lo (main (lo a)))
    (fun a q => (a.eq q.lo).and (q.hi.lt a.lo.hi.lo.lo))
  have b := (eq.pull (f:=t) (fun q => (tk_code q.lo.lo q.hi).cp (tk_code q.lo.hi q.hi))).all_where
    (Rel:=fun a q => a = lo q ∧ hi q < lo (triples (lo a)))
    (fun a q => (a.eq q.lo).and (q.hi.lt a.lo.hi.hi.lo))
  have c := (eq.pull (f:=w) (fun q =>
    ((tw_code q.lo.lo q.hi.lo).look q.hi.hi).cp ((tw_code q.lo.hi q.hi.lo).look q.hi.hi))).all_where
    (Rel:=fun a q => a = lo q ∧ lo (hi q) < lo (triples (lo a)) ∧ hi (hi q) < lo (tw (lo a) (lo (hi q))))
    (fun a q => (a.eq q.lo).and ((q.hi.lo.lt a.lo.hi.hi.lo).and (q.hi.hi.lt (tw_code a.lo q.hi.lo).lo)))
  have sh := Presented.static P basis (B:=fun p => Shape (lo p) (hi p)) (fun p => shape_code p.lo p.hi)
  refine (sh.and (a.and (b.and c))).congr (fun x _ q => ?_)
  rw [packed2_eq]
  unfold Readings
  constructor
  · rintro ⟨ss,aa,bb,cc⟩
    refine ⟨ss,fun i ih => ?_,fun i ih => ⟨?_,fun k kh => ?_⟩⟩
    · have e := aa (cp q i) ⟨(lo_cp _ _).symm,by simpa using ih⟩
      simpa only [m,lo_cp,hi_cp] using e
    · have e := bb (cp q i) ⟨(lo_cp _ _).symm,by simpa using ih⟩
      simpa only [t,lo_cp,hi_cp] using e
    · have e := cc (cp q (cp i k)) ⟨(lo_cp _ _).symm,by simpa using ih,by simpa using kh⟩
      simpa only [w,lo_cp,hi_cp] using e
  · rintro ⟨ss,aa,bb⟩
    refine ⟨ss,?_,?_,?_⟩
    · rintro d ⟨rfl,h⟩
      simpa only [m,lo_cp,hi_cp] using aa _ h
    · rintro d ⟨rfl,h⟩
      simpa only [t,lo_cp,hi_cp] using (bb _ h).1
    · rintro d ⟨rfl,h,k⟩
      simpa only [w,lo_cp,hi_cp] using (bb _ h).2 _ k

theorem actual_valid2 (P : RawPlan M) (basis : Refined P C R)
    {z i j : M.obj} (za : M.mem z P.a) (ia : M.mem i P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) :
    Presented R P.X (fun x q => Valid2 z i j x q) := by
  let f := fun u : N M => cp (lo (look (triples (lo u)) (lo (hi u))))
    (lo (look (triples (lo u)) (hi (hi u))))
  have h := ((first_symbol_presented P basis za ia zv si).pull (f:=f)
    (fun u => (u.lo.hi.hi.look u.hi.lo).lo.cp (u.lo.hi.hi.look u.hi.hi).lo)).neg.all_where
      (Rel:=fun q u => q = lo u ∧ lo (hi u) < lo (triples q) ∧ hi (hi u) < lo (triples q) ∧ lo (hi u) ≠ hi (hi u))
      (fun q u => (q.eq u.lo).and ((u.hi.lo.lt q.hi.hi.lo).and
        ((u.hi.hi.lt q.hi.hi.lo).and (u.hi.lo.eq u.hi.hi).neg)))
  refine h.congr (fun x _ q => ?_)
  rw [valid2_keys]
  constructor
  · intro e b c bb cc ne
    have g := e (cp q (cp b c)) ⟨(lo_cp _ _).symm,by simpa using bb,by simpa using cc,by simpa using ne⟩
    simpa only [f,lo_cp,hi_cp] using g
  · rintro e u ⟨rfl,bb,cc,ne⟩
    simpa only [f,lo_cp,hi_cp] using e _ _ bb cc ne

end IU4101ThirdRecordBorel
