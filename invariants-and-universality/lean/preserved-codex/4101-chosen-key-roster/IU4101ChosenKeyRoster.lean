import IU4101LowerWordReadback

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101RecordKeyFilter
open IU4101NumericBorel IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101LowerWordReadback Classical
noncomputable section
namespace IU4101ChosenKeyRoster
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 76000000
set_option maxRecDepth 17000

def original (P : RawPlan M) (B C E D : M.obj) (s names i : N M) :=
  symbolAt P B C E D s (look names i)

def First (P : RawPlan M) (B C E D : M.obj) (s names i : N M) :=
  ¬ ∃ j : N M, j < i ∧ original P B C E D s names j = original P B C E D s names i

theorem first_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {s names i : Γ → N M} (ds : Num A s) (dn : Num A names) (di : Num A i) :
    IU823FO.D A (fun x => First P B C E (D x) (s x) (names x) (i x)) := by
  unfold First
  apply IU823FO.D.neg
  apply IU823FO.D.exN
  let j := Num.norm (V.last A)
  exact (j.lt di.up).and ((symbol_at_code P B C E d.up ds.up (dn.up.look j)).eq
    (symbol_at_code P B C E d.up ds.up (dn.up.look di.up)))

def indices (P : RawPlan M) (B C E D : M.obj) (s names : N M) :=
  positions (First P B C E D s names) (lo names)

theorem indices_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {s names : Γ → N M} (ds : Num A s) (dn : Num A names) :
    Num A (fun x => indices P B C E (D x) (s x) (names x)) :=
  pos_code dn.lo (first_code P B C E d.up ds.up dn.up (Num.norm (V.last A)))

def triples (P : RawPlan M) (B C E D : M.obj) (s names : N M) :=
  let a := indices P B C E D s names
  tab (lo a) (fun i => cp (look names (look a i)) (cp (look a i) (emptyNum M)))

theorem triples_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {s names : Γ → N M} (ds : Num A s) (dn : Num A names) :
    Num A (fun x => triples P B C E (D x) (s x) (names x)) :=
  let a := indices_code P B C E d ds dn
  let i := a.up.look (Num.norm (V.last A))
  a.lo.tab ((dn.up.look i).cp (i.cp (Num.const (emptyNum M))))

theorem triples_read (P : RawPlan M) (B C E D : M.obj) (s names : N M) {i : N M}
    (h : i < lo (indices P B C E D s names)) :
    look (triples P B C E D s names) i =
      cp (look names (look (indices P B C E D s names) i))
        (cp (look (indices P B C E D s names) i) (emptyNum M)) :=
  let a := indices P B C E D s names
  let k := (Num.const a).look (Num.norm (V.root M))
  look_tab (a:=fun i => cp (look names (look a i)) (cp (look a i) (emptyNum M)))
    (graph_exists (((Num.const names).look k).cp (k.cp (Num.const (emptyNum M))))) h

/-- An actual internally finite distinct-key roster, using first
semantic appearances, retaining every original key. The visible
integer is the original position, so it identifies the old row
even when any subset of rows is later deleted. -/
theorem triples_spec (P : RawPlan M) (B C E D : M.obj) (s names : N M) :
    let l := triples P B C E D s names
    Distinct P B C E D s l ∧ NumeralsSeparate l ∧
      ∀ i : N M, i < lo names → ∃ j : N M, j < lo l ∧
        keyAt P B C E D s (look l j) = original P B C E D s names i := by
  let a := indices P B C E D s names
  let l := triples P B C E D s names
  let dp : TestCode (First P B C E D s names) := fun dj =>
    first_code P B C E (V.const D) (Num.const s) (Num.const names) dj
  have len : lo l = lo a := lo_tab _ _
  have rd {j : N M} (h : j < lo l) :=
    triples_read P B C E D s names (len ▸ h)
  have first {j : N M} (h : j < lo l) : First P B C E D s names (look a j) := by
    exact ((member_positions dp (lo names) (look a j)).mp ⟨j,len ▸ h,rfl⟩).2
  have ord {i j : N M} (lt : i < j) (hj : j < lo l) : look a i < look a j :=
    increasing_positions dp (lo names) i j lt (len ▸ hj)
  refine ⟨?_,?_,fun i hi => ?_⟩
  · intro i j hi hj ne same
    have same' : original P B C E D s names (look a i) = original P B C E D s names (look a j) := by
      rw [rd hi,rd hj] at same
      simpa only [keyAt,original,lo_cp] using same
    rcases total i j with (e|lt)|lt
    · exact ne e
    · exact first hj ⟨look a i,ord lt hj,same'⟩
    · exact first hi ⟨look a j,ord lt hi,same'.symm⟩
  · intro i j hi hj eq
    have e : look a i = look a j := by
      unfold numOf at eq
      simpa only [rd hi,rd hj,hi_cp,lo_cp] using eq
    rcases total i j with (h|lt)|lt
    · exact h
    · exact (ne_of_lt (ord lt hj) e).elim
    · exact (ne_of_lt (ord lt hi) e.symm).elim
  · let K (x : N M) := x < lo names ∧ original P B C E D s names x = original P B C E D s names i
    let x := Num.norm (V.root M)
    have code : IU823FO.D (base M) (fun t => K (asN M t)) :=
      (x.lt (Num.const (lo names))).and
        ((symbol_at_code P B C E (V.const D) (Num.const s) ((Num.const names).look x)).eq
          (V.const (original P B C E D s names i)))
    obtain ⟨k,h,isFirst⟩ := TraceP.least_exists code ⟨i,hi,rfl⟩
    have hk : First P B C E D s names k := by
      rintro ⟨j,jk,e⟩
      exact isFirst j jk ⟨IU823FO.trans jk h.1,e.trans h.2⟩
    obtain ⟨j,ja,eq⟩ := (member_positions dp (lo names) k).mpr ⟨h.1,hk⟩
    have jl : j < lo l := len.symm ▸ ja
    refine ⟨j,jl,?_⟩
    rw [rd jl]
    have rx : look (indices P B C E D s names) j = k := eq
    simpa only [keyAt,lo_cp,original,rx] using h.2

end IU4101ChosenKeyRoster
