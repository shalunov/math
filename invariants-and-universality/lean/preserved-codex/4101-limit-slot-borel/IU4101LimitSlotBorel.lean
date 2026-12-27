import IU4101LimitDigitBorel

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101NumericBorel
open IU4101CircuitExtension IU4101MaskEqualityCircuit IU4101TypedWords IU4101FirstSuccessorRecords
open IU4101SemanticSuccessor IU4101LimitSemanticSplice IU4101LimitLocation IU4101LimitDigitBorel IU4102.Native Classical
noncomputable section
namespace IU4101LimitSlotBorel
universe u
variable {M : Model.{u}} {C R : M.obj} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 24000000
set_option maxRecDepth 11000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def numericWord (v : N M) : M.obj := IU4101TypedWords.word (fun j : N M => j.v) v

theorem numeric_word_code {v : Γ → N M} (dv : Num A v) :
    V A (fun a => numericWord (v a)) :=
  IU311Internal.vTab dv.lo.v (dv.up.look (Num.norm (V.last A))).v

theorem numeric_word_spec (v : N M) :
    IU311Internal.On M (lo v).v (numericWord v) ∧
      ∀ j : N M, j < lo v → read M (numericWord v) j.v = (look v j).v := by
  have s := IU4101TypedWords.word_spec (fun j : N M => j.v) (fun d => d.v) v
  exact ⟨s.1.1,fun j h => by simpa only [numericWord,asN_v] using s.2 _ h⟩

theorem raw_word_spec {p : M.obj} (gp : IU4103.maps p M.omega M.omega) (n : N M) :
    WordOn (fun x => ∃ j : N M, x = j.v) (S n) (IU4101LimitLocation.word p n) ∧
      ∀ j : N M, j < S n → read M (IU4101LimitLocation.word p n) j.v = read M p j.v := by
  have past := word_past p n
  have g := IU4103.pastMaps gp (IU311Internal.bounded_nat (S n)) past
  have eq (j : M.obj) (h : M.mem j (S n).v) :
      read M (IU4101LimitLocation.word p n) j = read M p j :=
    (read_old gp ((IU4103.valPast past).mp (legal_read_old g h)).2).symm
  refine ⟨⟨?_,fun j h => ?_⟩,fun j h => eq j.v h⟩
  · intro t
    constructor
    · intro h
      obtain ⟨i,x,hi,_,px⟩ := g.1 _ h
      exact ⟨i,hi,(pair_iff _ _ _).mp px ▸ congrArg (M.ordered i) (read_old g ⟨t,h,px⟩).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact (val_iff _ _ _).mp (legal_read_old g hi)
  · have h' := (IU4103.typed g (legal_read_old g h)).2
    exact ⟨⟨_,h'⟩,rfl⟩

theorem raw_path_typed (P : RawPlan M) {u D : M.obj}
    (ua : M.mem u P.a) (lu : IU4102.lim u) (dx : M.mem D P.X) (k : N M) :
    IU4103.maps (rawPath u D k) M.omega M.omega := by
  have raw := (P.raw _).mp dx
  obtain ⟨d,ud⟩ := IU4103.total raw.family ua
  have gd := raw.limit u d ud lu
  unfold rawPath
  rw [read_old raw.family ud]
  exact (IU4103.typed gd (legal_read_old gd k.ok)).2

def WordFits (u D : M.obj) (a : N M) :=
  ∀ j : N M, j < lo (hi a) → digit u D (cp (cp (lo (lo (lo a))) j) (look (hi a) j))

theorem word_fits_presented (P : RawPlan M) (basis : Refined P C R)
    {u : M.obj} (ua : M.mem u P.a) (lu : IU4102.lim u) :
    Presented R P.X (WordFits u) := by
  let input (t : N M) := cp (cp (lo (lo (lo (lo t)))) (hi t)) (look (hi (lo t)) (hi t))
  have d := (actual_limit_digits P basis ua lu).pull (f:=input) (fun x =>
    ((x.lo.lo.lo.lo.cp x.hi).cp (x.lo.hi.look x.hi)))
  refine (d.all_where (Rel:=fun a t => a = lo t ∧ hi t < lo (hi a)) (fun a t =>
    (a.eq t.lo).and (t.hi.lt a.hi.lo))).congr (fun D _ a => ?_)
  constructor
  · intro h j jv
    have e := h (cp a j) ⟨(lo_cp _ _).symm,by simpa only [hi_cp] using jv⟩
    simpa only [input,lo_cp,hi_cp] using e
  · rintro h t ⟨rfl,jv⟩
    exact h (hi t) jv

def MatchAddress (L W u : M.obj) (a : N M) :=
  lo (hi a) = S (hi (lo (lo a))) ∧
    asN M (read M (wordBank W (rung L u (hi (lo (lo a))))) (numericWord (hi a))) = hi (lo a)

theorem match_address_code (L W u : M.obj) : TestCode (MatchAddress L W u) := by
  intro Γ A a da
  exact (da.hi.lo.eq da.lo.lo.hi.s).and
    ((Num.norm ((word_bank_code W (rung_code L u da.lo.lo.hi)).rd (numeric_word_code da.hi))).eq da.lo.hi)

def slotAt (L W u D : M.obj) (q : N M) :=
  asN M (address L W u (rawPath u D (lo (lo q))) (hi (lo q))) = hi q

/-- Detect the actual address of the finite restriction of the raw path
    using all of its (internally finite) digits and a fixed word bank.
    No topology or path code different from the printed one is used. -/
theorem actual_limit_slots (P : RawPlan M) (basis : Refined P C R)
    (L W : M.obj) {u : M.obj} (ua : M.mem u P.a) (lu : IU4102.lim u) :
    Presented R P.X (slotAt L W u) := by
  have c := word_fits_presented P basis ua lu
  have e := Presented.static P basis (match_address_code L W u)
  refine ((c.and e).exists_where (Rel:=fun q a => q = lo a) (fun x a => x.eq a.lo)).congr
    (fun D dx q => ?_)
  let p := rawPath u D (lo (lo q))
  let n := hi (lo q)
  have wp := raw_word_spec (raw_path_typed P ua lu dx (lo (lo q))) n
  constructor
  · rintro ⟨a,rfl,fit,len,num⟩
    change asN M (address L W u (rawPath u D (lo (lo (lo a)))) (hi (lo (lo a)))) = hi (lo a)
    have ww := raw_word_spec (raw_path_typed P ua lu dx (lo (lo (lo a)))) (hi (lo (lo a)))
    have e : numericWord (hi a) = IU4101LimitLocation.word (rawPath u D (lo (lo (lo a)))) (hi (lo (lo a))) := by
      apply IU311Internal.On.ext (len ▸ (numeric_word_spec (hi a)).1) ww.1.1
      intro j hj
      let i : N M := ⟨j,IU311Internal.bounded_nat _ _ hj⟩
      have h' : i < lo (hi a) := len.symm ▸ hj
      have ea := (numeric_word_spec (hi a)).2 i h'
      have eb := ww.2 i hj
      have ef := fit i h'
      change read M (rawPath u D (lo (lo (cp (cp (lo (lo (lo a))) i) (look (hi a) i)))))
        (hi (lo (cp (cp (lo (lo (lo a))) i) (look (hi a) i)))).v =
          (hi (cp (cp (lo (lo (lo a))) i) (look (hi a) i))).v at ef
      simp only [lo_cp,hi_cp] at ef
      exact ea.trans (ef.symm.trans eb.symm)
    simpa only [address,e] using num
  · intro eq
    obtain ⟨v,len,e⟩ := IU4101TypedWords.word_complete (fun j : N M => j.v) (fun d => d.v) wp.1
    refine ⟨cp q v,(lo_cp _ _).symm,?_,?_⟩
    · intro j hj
      change j < lo (hi (cp q v)) at hj
      simp only [hi_cp] at hj
      have e' : numericWord v = IU4101LimitLocation.word p n := e
      have ea := (numeric_word_spec v).2 j hj
      have eb := wp.2 j (len ▸ hj)
      rw [e'] at ea
      simpa only [digit,lo_cp,hi_cp,p] using eb.symm.trans ea
    · exact ⟨by simpa only [MatchAddress,lo_cp,hi_cp,n] using len,by
        simpa only [MatchAddress,lo_cp,hi_cp,show numericWord v = IU4101LimitLocation.word p n from e,
          p,n,slotAt,address] using eq⟩

def RungEq (c : RungValues M) (D : M.obj) (v : N M) :=
  c.value D (lo v) (lo (hi v)) = c.value D (lo v) (hi (hi v))

def PathStepEq (c : RungValues M) (L W u D : M.obj) (a : N M) :=
  coordinate c L W u D (lo (lo a)) (hi a) = coordinate c L W u D (hi (lo a)) (hi a)

theorem path_step_presented (P : RawPlan M) (basis : Refined P C R)
    (L W : M.obj) {u : M.obj} (ua : M.mem u P.a) (lu : IU4102.lim u)
    (c : RungValues M) (uniform : Presented R P.X (RungEq c)) :
    Presented R P.X (PathStepEq c L W u) := by
  let l (v : N M) := cp (cp (lo (lo (lo v))) (hi (lo v))) (lo (hi v))
  let r (v : N M) := cp (cp (hi (lo (lo v))) (hi (lo v))) (hi (hi v))
  let e (v : N M) := cp (hi (lo v)) (hi v)
  have slot := actual_limit_slots P basis L W ua lu
  have ls := slot.pull (f:=l) (fun d => (d.lo.lo.lo.cp d.lo.hi).cp d.hi.lo)
  have rs := slot.pull (f:=r) (fun d => (d.lo.lo.hi.cp d.lo.hi).cp d.hi.hi)
  have es := uniform.pull (f:=e) (fun d => d.lo.hi.cp d.hi)
  refine (((ls.and rs).and es).exists_where (Rel:=fun a v => a = lo v) (fun a v => a.eq v.lo)).congr
    (fun D _ a => ?_)
  constructor
  · rintro ⟨v,rfl,⟨vl,vr⟩,ve⟩
    unfold l slotAt at vl
    unfold r slotAt at vr
    unfold e RungEq at ve
    unfold PathStepEq coordinate
    simp only [lo_cp,hi_cp] at vl vr ve
    rw [vl,vr]
    exact ve
  · intro h
    let s := asN M (address L W u (rawPath u D (lo (lo a))) (hi a))
    let t := asN M (address L W u (rawPath u D (hi (lo a))) (hi a))
    refine ⟨cp a (cp s t),(lo_cp _ _).symm,⟨?_,?_⟩,?_⟩
    · simp only [l,slotAt,lo_cp,hi_cp,s]
    · simp only [r,slotAt,lo_cp,hi_cp,t]
    · simpa only [PathStepEq,coordinate,e,RungEq,lo_cp,hi_cp,s,t] using h

/-- The original-basis Borel splice is valid for the complete nonzero
    limit graph, provided there is one checked lower-rung equality
    circuit uniform in the actual model-numeral rung. Merely having
    individual finite-rank circuits does not supply that inlet. -/
theorem limit_equality_presented (P : RawPlan M) (basis : Refined P C R)
    (L W : M.obj) {u : M.obj} (ua : M.mem u P.a) (lu : IU4102.lim u)
    (c : RungValues M) (uniform : Presented R P.X (RungEq c)) :
    Presented R P.X (EqAt (limitBank c L W u)) := by
  have h := path_step_presented P basis L W ua lu c uniform
  refine (h.all_where (Rel:=fun q a => q = lo a) (fun q a => q.eq a.lo)).congr (fun D _ q => ?_)
  unfold EqAt
  change _ ↔ interpretation c L W u D (lo q) = interpretation c L W u D (hi q)
  have e := interpretation_spec c L W u D (lo q)
  have f := interpretation_spec c L W u D (hi q)
  constructor
  · intro z
    apply IU311Internal.On.ext e.1 f.1
    intro j hj
    let n : N M := ⟨j,hj⟩
    have k := z (cp q n) (lo_cp _ _).symm
    unfold PathStepEq at k
    simp only [lo_cp,hi_cp] at k
    exact (e.2 n).trans (k.trans (f.2 n).symm)
  · intro z a qa
    subst q
    exact ((e.2 (hi a)).symm.trans (congrArg (fun d => read M d (hi a).v) z)).trans (f.2 (hi a))

end IU4101LimitSlotBorel
