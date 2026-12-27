import IU4101ParentWordLift

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101LimitSlotBorel
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries
open IU4101ParentWordLift IU4101RawPayload IU4102.Native Classical
noncomputable section
namespace IU4101OrdinalWords
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 44000000
set_option maxRecDepth 14300
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- The rank's first numeric occurrence of a genuine semantic letter. -/
def nameOf (P : RawPlan M) (B C E D : M.obj) (r : N M) (e : M.obj) :=
  pick 0 (TraceP.Least (fun i => e = symbolAt P B C E D r i))

theorem name_code (P : RawPlan M) (B C E : M.obj) {D e : Γ → M.obj} {r : Γ → N M}
    (dD : V A D) (dr : Num A r) (de : V A e) :
    Num A (fun x => nameOf P B C E (D x) (r x) (e x)) := by
  unfold nameOf TraceP.Least
  apply Num.pick
  let i := Num.norm (V.last A)
  apply IU823FO.D.and (de.up.eq (symbol_at_code P B C E dD.up dr.up i))
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt i.up).imp (de.up.up.eq (symbol_at_code P B C E dD.up.up dr.up.up j)).neg

theorem first_name {P : RawPlan M} {B C E D e : M.obj} {r : N M}
    (he : M.mem e (Alphabet P B C E D r)) :
    TraceP.Least (fun i => e = symbolAt P B C E D r i) (nameOf P B C E D r e) := by
  have exists_name := (alphabet_members P B C E D r e).mp he
  obtain ⟨i,hi⟩ := TraceP.least_exists
    ((V.const e).eq (symbol_at_code P B C E (V.const D) (Num.const r) (Num.norm (V.root M))))
    exists_name
  have eq : nameOf P B C E D r e = i :=
    pick_spec hi (fun _ h => anti (TraceP.Least.le h hi.1) (TraceP.Least.le hi h.1))
  exact eq.symm ▸ hi

/-- Internal ordinal finite words, using the exact rank-alphabet letters
    and including empty words, repetitions, and nonstandard finite lengths. -/
def wordAt (P : RawPlan M) (B C E D : M.obj) (r v : N M) :=
  IU4101TypedWords.word (symbolAt P B C E D r) v

theorem word_at_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {r v : Γ → N M}
    (dD : V A D) (dr : Num A r) (dv : Num A v) : V A (fun x => wordAt P B C E (D x) (r x) (v x)) :=
  IU311Internal.vTab dv.lo.v (symbol_at_code P B C E dD.up dr.up (dv.up.look (Num.norm (V.last A))))

theorem word_at_spec (P : RawPlan M) (B C E D : M.obj) (r v : N M) :
    Word (Alphabet P B C E D r) (lo v) (wordAt P B C E D r v) ∧
    ∀ j, M.mem j (lo v).v →
      IU823FO.read M (wordAt P B C E D r v) j = symbolAt P B C E D r (look v (asN M j)) := by
  have h := IU4101TypedWords.word_spec (symbolAt P B C E D r)
    (fun dn => symbol_at_code P B C E (V.const D) (Num.const r) dn) v
  exact ⟨⟨h.1.1,fun i hi => (alphabet_members P B C E D r _).mpr (h.1.2 i hi)⟩,h.2⟩

def codeWord (P : RawPlan M) (B C E D : M.obj) (r n : N M) (w : M.obj) :=
  tab n (fun j => nameOf P B C E D r (IU823FO.read M w j.v))

theorem code_word_read {P : RawPlan M} {B C E D w : M.obj} {r n : N M}
    {j : N M} (hj : j < n) :
    look (codeWord P B C E D r n w) j = nameOf P B C E D r (IU823FO.read M w j.v) :=
  look_tab (graph_exists (name_code P B C E (V.const D) (Num.const r)
    ((V.const w).rd (Num.norm (V.root M)).v))) hj

theorem word_surjective {P : RawPlan M} {B C E D w : M.obj} {r n : N M}
    (h : Word (Alphabet P B C E D r) n w) :
    lo (codeWord P B C E D r n w) = n ∧ wordAt P B C E D r (codeWord P B C E D r n w) = w := by
  let v := codeWord P B C E D r n w
  have l : lo v = n := lo_tab n _
  refine ⟨l,?_⟩
  have ww := word_at_spec P B C E D r v
  have on : IU311Internal.On M n.v (wordAt P B C E D r v) := by
    have on' := ww.1.1
    generalize eq : wordAt P B C E D r v = T at on' ⊢
    exact l ▸ on'
  apply IU311Internal.On.ext on h.1
  intro j jh
  let k := asN M j
  have jn : M.mem j M.omega := IU311Internal.bounded_nat n j jh
  have jv : k.v = j := congrArg N.v (asN_v ⟨j,jn⟩)
  have h' : k < n := by
    change M.mem k.v n.v
    rwa [jv]
  have j' : M.mem j (lo v).v := by
    rw [l]
    exact jh
  change read M (wordAt P B C E D r v) j = read M w j
  rw [ww.2 j j']
  change symbolAt P B C E D r (look (codeWord P B C E D r n w) k) = read M w j
  rw [code_word_read h',jv]
  exact (first_name (h.2 j jh)).1.symm

def entry (P : RawPlan M) (B C E D : M.obj) (r v : N M) :=
  M.ordered (lo v).v (wordAt P B C E D r v)

theorem entry_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {r v : Γ → N M}
    (dD : V A D) (dr : Num A r) (dv : Num A v) : V A (fun x => entry P B C E (D x) (r x) (v x)) :=
  dv.lo.v.ord (word_at_code P B C E dD dr dv)

def Words (P : RawPlan M) (B C E D : M.obj) (r : N M) :=
  pick M.empty (fun Y => ∀ x, M.mem x Y ↔ ∃ v : N M, x = entry P B C E D r v)

theorem word_set_exact (P : RawPlan M) (B C E D : M.obj) (r : N M) (x : M.obj) :
    M.mem x (Words P B C E D r) ↔ ∃ v : N M, x = entry P B C E D r v := by
  obtain ⟨Y,h⟩ := IU823FO.replace M.omega
    (entry_code P B C E (V.const D) (Num.const r) (Num.norm (V.root M)))
  have e (x : M.obj) : M.mem x Y ↔ ∃ v : N M, x = entry P B C E D r v := by
    refine (h x).trans ⟨?_,?_⟩
    · rintro ⟨j,_,e⟩
      exact ⟨asN M j,e⟩
    · rintro ⟨v,e⟩
      exact ⟨v.v,v.ok,by simpa only [asN_v] using e⟩
  unfold Words
  rw [pick_spec e (fun _ hz => M.ext _ _ (fun j => (hz j).trans (e j).symm))]
  exact e x

theorem words_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {r : Γ → N M}
    (dD : V A D) (dr : Num A r) : V A (fun x => Words P B C E (D x) (r x)) := by
  unfold Words
  apply V.pick (V.const M.empty)
  apply IU823FO.D.all
  let v := V.last A.up
  let Y := (V.last A).up
  have h : IU823FO.D A.up.up (fun t => ∃ a : N M, t.2 = entry P B C E (D t.1.1) (r t.1.1) a) := by
    apply IU823FO.D.exN
    let a := Num.norm (V.last A.up.up)
    exact v.up.eq (entry_code P B C E dD.up.up.up dr.up.up.up a)
  exact (((v.mem Y).imp h).and (h.imp (v.mem Y))).congr (fun _ => iff_def.symm)

theorem words_complete (P : RawPlan M) (B C E D : M.obj) (r : N M) (n : N M) (w : M.obj) :
    M.mem (M.ordered n.v w) (Words P B C E D r) ↔ Word (Alphabet P B C E D r) n w := by
  rw [word_set_exact]
  constructor
  · rintro ⟨v,e⟩
    obtain ⟨e',w'⟩ := IU4101ParentedValueBank.ordered_eq.mp e
    have l : n = lo v := N.ext e'
    rw [l,w']
    exact (word_at_spec P B C E D r v).1
  · intro wanted
    obtain ⟨len,ev⟩ := word_surjective wanted
    refine ⟨codeWord P B C E D r n w,?_⟩
    unfold entry
    rw [ev,len]

/-- One real internal roster of all model-finite words at every active
    rank of the original ordinal of the actual RawPlan. -/
theorem actual_word_bank (P : RawPlan M) (B C E D : M.obj) :
    ∃ bank, IU4102.fam bank (IU4102.el P.a) ∧
      (∀ j Y, IU4102.val bank j Y ↔ M.mem j P.a ∧ Y = Words P B C E D (rankIndex P j)) ∧
      ∀ j Y n w, IU4102.val bank j Y →
        (M.mem (M.ordered n.v w) Y ↔ Word (Alphabet P B C E D (rankIndex P j)) n w) := by
  obtain ⟨f,g,r⟩ := graph_exact P.a (P:=fun _ => True)
    (words_code P B C E (V.const D) (rank_index_code P (V.root M))) (fun _ _ => trivial)
  refine ⟨f,g,r,?_⟩
  intro j Y n w h
  rw [(r _ _).mp h |>.2]
  exact words_complete P B C E D (rankIndex P j) n w

end IU4101OrdinalWords
