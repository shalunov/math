import IU4101SuccessorRecords

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries
open IU4101ParentWordLift IU4101OrdinalWords IU4101SuccessorRecords IU4101RawPayload IU4101NumericBorel
open IU4102.Native Classical
noncomputable section
namespace IU4101RecordKeyFilter
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def emptyNum (M : Model.{u}) := tab (0 : N M) (fun _ => (0 : N M))
def positions (p : N M → Prop) (n : N M) :=
  iter (emptyNum M) (fun i w => if p i then snoc w i else w) n

theorem pos_code {p : Γ → N M → Prop} {n : Γ → N M} (dn : Num A n)
    (dp : IU823FO.D A.up (fun z => p z.1 (asN M z.2))) :
    Num A (fun x => positions (p x) (n x)) :=
  Num.iter (s:=fun x i w => if p x i then snoc w i else w)
    (Num.const (emptyNum M)) dn
    (Num.cond dp.up (snoc_code (Num.norm (V.last A.up)) (Num.norm (V.last A)).up) (Num.norm (V.last A.up)))

theorem step (p : N M → Prop) (dp : TestCode p) : Step (fun i w => if p i then snoc w i else w) :=
  fun di dw => Num.cond (dp di) (snoc_code dw di) dw

theorem pos_zero {p : N M → Prop} (dp : TestCode p) : positions p 0 = emptyNum M :=
  iter_zero _ (step p dp)

theorem pos_succ {p : N M → Prop} (dp : TestCode p) (n : N M) :
    positions p (S n) = (if p n then snoc (positions p n) n else positions p n) :=
  iter_succ _ (step p dp) n

theorem positions_code {p : N M → Prop} (dp : TestCode p) : MapCode (positions p) :=
  fun d => pos_code (p:=fun _ => p) d (dp (Num.norm (V.last _)))

theorem member_positions {p : N M → Prop} (dp : TestCode p) (n x : N M) :
    (∃ i : N M, i < lo (positions p n) ∧ look (positions p n) i = x) ↔ x < n ∧ p x := by
  let F (n : N M) := (∃ i : N M, i < lo (positions p n) ∧ look (positions p n) i = x) ↔ x < n ∧ p x
  have code : IU823FO.D (base M) (fun y => F (asN M y)) := by
    let n := Num.norm (V.root M)
    let i := Num.norm (V.last (base M))
    have q : IU823FO.D (base M) (fun y => ∃ i : N M, i < lo (positions p (asN M y)) ∧ look (positions p (asN M y)) i = x) := by
      apply IU823FO.D.exN
      exact (i.lt (positions_code dp n).up.lo).and (((positions_code dp n).up.look i).eq (Num.const x))
    let r := ((Num.const x).lt n).and (dp (Num.const x))
    exact ((q.imp r).and (r.imp q)).congr (fun _ => iff_def.symm)
  apply IU823FO.D.ind (r:=F) code _ _ n
  · unfold F
    rw [pos_zero dp,show lo (emptyNum M) = 0 from lo_tab _ _]
    exact ⟨fun ⟨i,h,_⟩ => (lt0 i h).elim,fun h => (lt0 x h.1).elim⟩
  · intro k ih
    unfold F
    rw [pos_succ dp]
    by_cases pk : p k
    · rw [show (if p k then snoc (positions p k) k else positions p k) = snoc (positions p k) k from ite_eq_left pk]
      constructor
      · rintro ⟨i,hi,v⟩
        rw [snoc_len] at hi
        rcases ltS.mp hi with e|lt
        · rw [e,snoc_read_last] at v
          exact ⟨v ▸ next k,v ▸ pk⟩
        · rw [snoc_read_old _ _ lt] at v
          obtain ⟨g,gp⟩ := ih.mp ⟨i,lt,v⟩
          exact ⟨IU823FO.trans g (next k),gp⟩
      · rintro ⟨lt,px⟩
        rcases ltS.mp lt with e|lt
        · refine ⟨lo (positions p k),?_ ,(snoc_read_last _ _).trans e.symm⟩
          rw [snoc_len]
          exact next _
        · obtain ⟨i,hi,v⟩ := ih.mpr ⟨lt,px⟩
          exact ⟨i,by rw [snoc_len]; exact IU823FO.trans hi (next _), (snoc_read_old _ _ hi).trans v⟩
    · simp only [pk,↓reduceIte]
      refine ih.trans ⟨fun h => ⟨IU823FO.trans h.1 (next _),h.2⟩,fun h => ?_⟩
      rcases ltS.mp h.1 with e|g
      · exact (pk (e ▸ h.2)).elim
      · exact ⟨g,h.2⟩

theorem increasing_positions {p : N M → Prop} (dp : TestCode p) (n : N M) :
    ∀ i j : N M, i < j → j < lo (positions p n) → look (positions p n) i < look (positions p n) j := by
  let F (n : N M) := ∀ i j : N M, i < j → j < lo (positions p n) → look (positions p n) i < look (positions p n) j
  have code : IU823FO.D (base M) (fun y => F (asN M y)) := by
    apply IU823FO.D.allN
    apply IU823FO.D.allN
    let n := (positions_code dp (Num.norm (V.root M))).up.up
    let i := (Num.norm (V.last (base M))).up
    let j := Num.norm (V.last (base M).up)
    exact (i.lt j).imp ((j.lt n.lo).imp ((n.look i).lt (n.look j)))
  apply IU823FO.D.ind (r:=F) code _ _ n
  · intro i j _ h
    rw [pos_zero dp,show lo (emptyNum M) = 0 from lo_tab _ _] at h
    exact (lt0 j h).elim
  · intro k ih i j ij jv
    by_cases pk : p k
    · rw [pos_succ dp,show (if p k then snoc (positions p k) k else positions p k) = snoc (positions p k) k from ite_eq_left pk] at jv ⊢
      rw [snoc_len] at jv
      rcases ltS.mp jv with e|g
      · rw [e,snoc_read_last]
        have h : i < lo (positions p k) := e ▸ ij
        rw [snoc_read_old _ _ h]
        exact ((member_positions dp k _).mp ⟨i,h,rfl⟩).1
      · rw [snoc_read_old _ _ g,snoc_read_old _ _ (IU823FO.trans ij g)]
        exact ih i j ij g
    · rw [pos_succ dp,show (if p k then snoc (positions p k) k else positions p k) = positions p k from ite_eq_right pk] at jv ⊢
      exact ih i j ij jv

def Seen (P : RawPlan M) (B C E D : M.obj) (s U l i : N M) :=
  ∃ j : N M, j < lo U ∧ keyAt P B C E D s (look l i) = symbolAt P B C E D s (look U j)

theorem seen_code (P : RawPlan M) (B C E : M.obj)
    {D : Γ → M.obj} {s U l i : Γ → N M} (dD : V A D)
    (ds : Num A s) (dU : Num A U) (dl : Num A l) (di : Num A i) :
    IU823FO.D A (fun x => Seen P B C E (D x) (s x) (U x) (l x) (i x)) := by
  apply IU823FO.D.exN
  let j := Num.norm (V.last A)
  exact (j.lt dU.up.lo).and
    ((symbol_at_code P B C E dD.up ds.up (dl.up.look di.up).lo).eq
      (symbol_at_code P B C E dD.up ds.up (dU.up.look j)))

def filterIndex (P : RawPlan M) (B C E D : M.obj) (s U l : N M) :=
  positions (Seen P B C E D s U l) (lo l)

def restrictKeys (P : RawPlan M) (B C E D : M.obj) (s U l : N M) :=
  let y := filterIndex P B C E D s U l
  tab (lo y) (fun j => look l (look y j))

theorem filter_index_code (P : RawPlan M) (B C E : M.obj)
    {D : Γ → M.obj} {s U l : Γ → N M} (dD : V A D) (ds : Num A s) (dU : Num A U) (dl : Num A l) :
    Num A (fun x => filterIndex P B C E (D x) (s x) (U x) (l x)) :=
  pos_code dl.lo (seen_code P B C E dD.up ds.up dU.up dl.up (Num.norm (V.last A)))

theorem restrict_keys_code (P : RawPlan M) (B C E : M.obj)
    {D : Γ → M.obj} {s U l : Γ → N M} (dD : V A D) (ds : Num A s) (dU : Num A U) (dl : Num A l) :
    Num A (fun x => restrictKeys P B C E (D x) (s x) (U x) (l x)) :=
  let d := filter_index_code P B C E dD ds dU dl
  d.lo.tab (dl.up.look (d.up.look (Num.norm (V.last A))))

theorem restrict_key_read {P : RawPlan M} {B C E D : M.obj} {s U l j : N M}
    (h : j < lo (filterIndex P B C E D s U l)) :
    look (restrictKeys P B C E D s U l) j = look l (look (filterIndex P B C E D s U l) j) :=
  look_tab (a:=fun j => look l (look (filterIndex P B C E D s U l) j))
    (graph_exists ((Num.const l).look ((Num.const (filterIndex P B C E D s U l)).look
      (Num.norm (V.root M))))) h

/-- Exactly the original successor restriction's deleted-key step:
    keep in order all and only those original triples whose genuine
    key occurs anywhere in the test word. Keys remain genuinely
    distinct. No numerical aliases are used to decide membership. -/
theorem exact_key_filter {P : RawPlan M} {B C E D : M.obj} {s U l : N M}
    (h : Distinct P B C E D s l) :
    let f := filterIndex P B C E D s U l
    let out := restrictKeys P B C E D s U l
    lo out = lo f ∧
      (∀ i j : N M, i < j → j < lo f → look f i < look f j) ∧
      (∀ k : N M, (∃ i : N M, i < lo f ∧ look f i = k) ↔ k < lo l ∧ Seen P B C E D s U l k) ∧
      (∀ i : N M, i < lo f → look out i = look l (look f i)) ∧ Distinct P B C E D s out := by
  let f := filterIndex P B C E D s U l
  let out := restrictKeys P B C E D s U l
  have e : lo out = lo f := lo_tab _ _
  have code : TestCode (Seen P B C E D s U l) :=
    fun k => seen_code P B C E (V.const D) (Num.const s) (Num.const U) (Num.const l) k
  have inc := increasing_positions code (lo l)
  have mem := member_positions code (lo l)
  refine ⟨e,inc,mem,(fun i hi => restrict_key_read hi),?_⟩
  intro i j hi hj ne
  have iF : i < lo f := e ▸ hi
  have jF : j < lo f := e ▸ hj
  rw [restrict_key_read iF,restrict_key_read jF]
  apply h (look f i) (look f j)
    ((mem _).mp ⟨i,iF,rfl⟩).1 ((mem _).mp ⟨j,jF,rfl⟩).1
  intro eq
  rcases total i j with (same|lt)|lt
  · exact ne same
  · exact ne_of_lt (inc i j lt jF) eq
  · exact ne_of_lt (inc j i lt iF) eq.symm

end IU4101RecordKeyFilter
