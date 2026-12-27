import IU4101PhysicalLabelWord

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101RawPayload IU4101ActualSuccessorNOR
open IU4101NumericBorel IU4101RenderedRestrictionWords IU4102.Native Classical
noncomputable section
namespace IU4101UpperRenderedWord
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 72000000
set_option maxRecDepth 17000

def packet (s r U a : N M) := cp s (cp r (cp U a))

def aliasFor (P : RawPlan M) (B C E D : M.obj) (s r a : N M) :=
  letterAlias P B C E D (packet s r 0 a)

theorem alias_for_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {s r a : Γ → N M} (ds : Num A s) (dr : Num A r) (da : Num A a) :
    Num A (fun x => aliasFor P B C E (D x) (s x) (r x) (a x)) :=
  letter_alias_code P B C E d (ds.cp (dr.cp ((Num.const 0).cp da)))

theorem alias_static (P : RawPlan M) (B C E D : M.obj) (s r U a : N M) :
    letterAlias P B C E D (packet s r U a) = aliasFor P B C E D s r a := by
  simp only [letterAlias,aliasFor,aliasInput,packet,sRank,rRank,IU4101RenderedRestrictionWords.datum,lo_cp,hi_cp]

def differentDigit (P : RawPlan M) (T B C E D : M.obj) (s r a b j : N M) :=
  let y := symbolAt P B C E D s j
  IU4101SuccessorAlphabet.rho P B C E D (plane P T r) s r (aliasFor P B C E D s r a) y ≠
    IU4101SuccessorAlphabet.rho P B C E D (plane P T r) s r (aliasFor P B C E D s r b) y

theorem different_digit_code (P : RawPlan M) (T B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {s r a b j : Γ → N M} (ds : Num A s) (dr : Num A r) (da : Num A a) (db : Num A b) (dj : Num A j) :
    IU823FO.D A (fun x => differentDigit P T B C E (D x) (s x) (r x) (a x) (b x) (j x)) :=
  let z := plane_code P T dr
  let x := symbol_at_code P B C E d ds dj
  ((IU4101SuccessorAlphabet.rho_code P B C E d z x ds dr (alias_for_code P B C E d ds dr da)).eq
    (IU4101SuccessorAlphabet.rho_code P B C E d z x ds dr (alias_for_code P B C E d ds dr db))).neg

def firstWitness (P : RawPlan M) (T B C E D : M.obj) (s r a b : N M) :=
  pick 0 (TraceP.Least (differentDigit P T B C E D s r a b))

theorem first_witness_code (P : RawPlan M) (T B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {s r a b : Γ → N M} (ds : Num A s) (dr : Num A r) (da : Num A a) (db : Num A b) :
    Num A (fun x => firstWitness P T B C E (D x) (s x) (r x) (a x) (b x)) := by
  unfold firstWitness TraceP.Least
  apply Num.pick
  let i := Num.norm (V.last A)
  apply IU823FO.D.and (different_digit_code P T B C E d.up ds.up dr.up da.up db.up i)
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt i.up).imp (different_digit_code P T B C E d.up.up ds.up.up dr.up.up da.up.up db.up.up j).neg

theorem real_split_witness {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r a b : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r))
    (pZ : IU4102.val T (rank P.I r) (plane P T r))
    (diff : symbolAt P B C E D r a ≠ symbolAt P B C E D r b) :
    IU4101SuccessorAlphabet.tag (aliasFor P B C E D s r a) ≠
      IU4101SuccessorAlphabet.tag (aliasFor P B C E D s r b) ∨
      differentDigit P T B C E D s r a b (firstWitness P T B C E D s r a b) := by
  let v := aliasFor P B C E D s r a
  let w := aliasFor P B C E D s r b
  have x {c : N M} : symbolAt P B C E D r c =
      IU4101SuccessorAlphabet.letter P B C E D s r (aliasFor P B C E D s r c) := by
    have e := alias_owns (P:=P) (B:=B) (C:=C) (E:=E) (D:=D) (q:=packet s r 0 c)
    simp only [packet,sRank,rRank,IU4101RenderedRestrictionWords.datum,lo_cp,hi_cp] at e
    exact e sa ra sr
  by_cases g : IU4101SuccessorAlphabet.tag v = IU4101SuccessorAlphabet.tag w
  · refine .inr ?_
    have ex : ∃ j : N M, differentDigit P T B C E D s r a b j := by
      apply Classical.byContradiction
      intro no
      apply diff
      rw [x,x]
      apply (IU4101SuccessorAlphabet.rho_reflects diagram tw lad ha dx sa ra sr pZ).mp
      refine ⟨g,fun t ht => ?_⟩
      obtain ⟨j,ej⟩ := (alphabet_members P B C E D s t).mp ht
      rw [ej]
      exact Classical.byContradiction (fun h => no ⟨j,h⟩)
    obtain ⟨j,hj⟩ := TraceP.least_exists (different_digit_code P T B C E (V.const D)
      (Num.const s) (Num.const r) (Num.const a) (Num.const b) (Num.norm (V.root M))) ex
    have e : firstWitness P T B C E D s r a b = j :=
      pick_spec hj (fun _ h => anti (TraceP.Least.le h hj.1) (TraceP.Least.le hj h.1))
    exact e.symm ▸ hj.1
  · exact .inl g

theorem rendered_word_split {P : RawPlan M} {T B C E D : M.obj} {s r U a b i : N M}
    (sa : active P s) (ra : active P r) (sr : IU4102.succ (rank P.I s) (rank P.I r))
    (ia : i < lo a) (ib : i < lo b)
    (witness : IU4101SuccessorAlphabet.tag (aliasFor P B C E D s r (look a i)) ≠
        IU4101SuccessorAlphabet.tag (aliasFor P B C E D s r (look b i)) ∨
      ∃ j : N M, j < lo U ∧ differentDigit P T B C E D s r (look a i) (look b i) (look U j)) :
    wordRender P T B C E D (packet s r U a) ≠ wordRender P T B C E D (packet s r U b) := by
  intro eq
  have reads (v : N M) (iv : i < lo v) :
      look (wordRender P T B C E D (packet s r U v)) i =
        letterRender P T B C E D (packet s r U (look v i)) := by
    have h := (word_render_read P T B C E D (packet s r U v)).2
    simp only [packet,IU4101RenderedRestrictionWords.datum,sRank,rRank,tests,hi_cp,lo_cp] at h
    exact h i iv
  have er := congrArg (fun z => look z i) eq
  rw [reads a ia,reads b ib] at er
  have details (z : N M) :=
    letter_render_exact (P:=P) (T:=T) (B:=B) (C:=C) (E:=E) (D:=D)
      (q:=packet s r U z)
      (by simpa only [packet,sRank,lo_cp] using sa)
      (by simpa only [packet,rRank,hi_cp,lo_cp] using ra)
      (by simpa only [packet,sRank,rRank,hi_cp,lo_cp] using sr)
  have tag (z : N M) : lo (letterRender P T B C E D (packet s r U z)) =
      IU4101SuccessorAlphabet.tag (aliasFor P B C E D s r z) := by
    simpa only [alias_static] using (details z).2.1
  rcases witness with t|⟨j,uj,d⟩
  · exact t ((tag _).symm.trans ((congrArg lo er).trans (tag _)))
  · have row (z : N M) : look (hi (letterRender P T B C E D (packet s r U z))) j =
        IU4101SuccessorAlphabet.rho P B C E D (plane P T r) s r
          (aliasFor P B C E D s r z) (symbolAt P B C E D s (look U j)) := by
      have h := (details z).2.2.2
      simp only [alias_static] at h
      simp only [tests,rRank,sRank,packet,hi_cp,lo_cp] at h
      exact h j uj
    exact d ((row _).symm.trans ((congrArg (fun z => look (hi z) j) er).trans (row _)))

end IU4101UpperRenderedWord
