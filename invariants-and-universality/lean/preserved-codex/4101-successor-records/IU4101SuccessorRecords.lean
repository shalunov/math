import IU4101OrdinalWords

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries
open IU4101ParentWordLift IU4101OrdinalWords IU4101RawPayload IU4102.Native Classical
noncomputable section
namespace IU4101SuccessorRecords
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 50000000
set_option maxRecDepth 14300
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def keyAt (P : RawPlan M) (B C E D : M.obj) (s t : N M) :=
  symbolAt P B C E D s (lo t)

def tripleAt (P : RawPlan M) (B C E D : M.obj) (s r t : N M) :=
  M.ordered (keyAt P B C E D s t) (M.ordered (lo (hi t)).v (entry P B C E D r (hi (hi t))))

theorem triple_at_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj}
    {s r t : Γ → N M} (dD : V A D) (ds : Num A s) (dr : Num A r) (dt : Num A t) :
    V A (fun x => tripleAt P B C E (D x) (s x) (r x) (t x)) :=
  (symbol_at_code P B C E dD ds dt.lo).ord
    (dt.hi.lo.v.ord (entry_code P B C E dD dr dt.hi.hi))

def Triple (P : RawPlan M) (B C E D : M.obj) (s r : N M) (x : M.obj) :=
  ∃ (d : M.obj) (m n : N M) (w : M.obj), M.mem d (Alphabet P B C E D s) ∧
    Word (Alphabet P B C E D r) n w ∧ x = M.ordered d (M.ordered m.v (M.ordered n.v w))

theorem triple_ordered {P : RawPlan M} {B C E D x : M.obj} {s r : N M} :
    Triple P B C E D s r x ↔ ∃ t : N M, x = tripleAt P B C E D s r t := by
  constructor
  · rintro ⟨d,m,n,w,hd,hw,rfl⟩
    obtain ⟨q,eq⟩ := (alphabet_members P B C E D s d).mp hd
    obtain ⟨ev,wv⟩ := word_surjective hw
    refine ⟨cp q (cp m (codeWord P B C E D r n w)),?_⟩
    simp only [tripleAt,keyAt,lo_cp,hi_cp,entry,ev,wv,eq]
  · rintro ⟨t,rfl⟩
    exact ⟨_,lo (hi t),lo (hi (hi t)),wordAt P B C E D r (hi (hi t)),
      (alphabet_members P B C E D s _).mpr ⟨lo t,rfl⟩,(word_at_spec P B C E D r _).1,rfl⟩

def keyOf (M : Model.{u}) (x : M.obj) := pick M.empty (fun d => ∃ y, x = M.ordered d y)
theorem key_of_code {x : Γ → M.obj} (d : V A x) : V A (fun z => keyOf M (x z)) := by
  unfold keyOf
  apply V.pick (V.const M.empty)
  apply IU823FO.D.ex
  exact d.up.up.eq ((V.last A).up.ord (V.last A.up))

theorem key_of_ordered (x y : M.obj) : keyOf M (M.ordered x y) = x :=
  pick_spec ⟨y,rfl⟩ (fun _ ⟨_,h⟩ => (IU4101ParentedValueBank.ordered_eq.mp h).1.symm)

def triplesAt (P : RawPlan M) (B C E D : M.obj) (s r l : N M) :=
  IU4101TypedWords.word (tripleAt P B C E D s r) l

theorem triples_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj}
    {s r l : Γ → N M} (dD : V A D) (ds : Num A s) (dr : Num A r) (dl : Num A l) :
    V A (fun x => triplesAt P B C E (D x) (s x) (r x) (l x)) :=
  IU311Internal.vTab dl.lo.v (triple_at_code P B C E dD.up ds.up dr.up
    (dl.up.look (Num.norm (V.last A))))

theorem triples_read (P : RawPlan M) (B C E D : M.obj) (s r l : N M) :
    IU311Internal.On M (lo l).v (triplesAt P B C E D s r l) ∧
      ∀ i, M.mem i (lo l).v → read M (triplesAt P B C E D s r l) i =
        tripleAt P B C E D s r (look l (asN M i)) := by
  have h := IU4101TypedWords.word_spec (tripleAt P B C E D s r)
    (fun dt => triple_at_code P B C E (V.const D) (Num.const s) (Num.const r) dt) l
  exact ⟨h.1.1,h.2⟩

def Distinct (P : RawPlan M) (B C E D : M.obj) (s l : N M) :=
  ∀ i j : N M, i < lo l → j < lo l → i ≠ j →
    keyAt P B C E D s (look l i) ≠ keyAt P B C E D s (look l j)

theorem distinct_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {s l : Γ → N M}
    (dD : V A D) (ds : Num A s) (dl : Num A l) :
    IU823FO.D A (fun x => Distinct P B C E (D x) (s x) (l x)) := by
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  let l := dl.up.up
  exact (i.lt l.lo).imp ((j.lt l.lo).imp ((i.eq j).neg.imp
      ((symbol_at_code P B C E dD.up.up ds.up.up (l.look i).lo).eq
        (symbol_at_code P B C E dD.up.up ds.up.up (l.look j).lo)).neg))

def TripleTable (P : RawPlan M) (B C E D : M.obj) (s r k : N M) (f : M.obj) :=
  IU311Internal.On M k.v f ∧ (∀ i, M.mem i k.v → Triple P B C E D s r (read M f i)) ∧
    ∀ i j, M.mem i k.v → M.mem j k.v → i ≠ j →
      keyOf M (read M f i) ≠ keyOf M (read M f j)

theorem triple_table_valid {P : RawPlan M} {B C E D : M.obj} {s r l : N M}
    (hl : Distinct P B C E D s l) :
    TripleTable P B C E D s r (lo l) (triplesAt P B C E D s r l) := by
  have rd := triples_read P B C E D s r l
  refine ⟨rd.1,?_,?_⟩
  · intro i hi
    exact triple_ordered.mpr ⟨_,rd.2 i hi⟩
  · intro i j hi hj ij
    let a : N M := ⟨i,IU311Internal.bounded_nat _ _ hi⟩
    let b : N M := ⟨j,IU311Internal.bounded_nat _ _ hj⟩
    have ab : a ≠ b := fun e => ij (congrArg N.v e)
    rw [rd.2 i hi,rd.2 j hj,show asN M i = a from asN_v a,show asN M j = b from asN_v b]
    unfold tripleAt
    rw [key_of_ordered,key_of_ordered]
    exact hl a b hi hj ab

def tripleName (P : RawPlan M) (B C E D : M.obj) (s r : N M) (x : M.obj) :=
  pick 0 (TraceP.Least (fun t => x = tripleAt P B C E D s r t))

theorem triple_name_code (P : RawPlan M) (B C E : M.obj) {D x : Γ → M.obj} {s r : Γ → N M}
    (dD : V A D) (ds : Num A s) (dr : Num A r) (dx : V A x) :
    Num A (fun k => tripleName P B C E (D k) (s k) (r k) (x k)) := by
  unfold tripleName TraceP.Least
  apply Num.pick
  let i := Num.norm (V.last A)
  apply IU823FO.D.and (dx.up.eq (triple_at_code P B C E dD.up ds.up dr.up i))
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt i.up).imp (dx.up.up.eq (triple_at_code P B C E dD.up.up ds.up.up dr.up.up j)).neg

theorem triple_name_exact {P : RawPlan M} {B C E D x : M.obj} {s r : N M} (h : Triple P B C E D s r x) :
    x = tripleAt P B C E D s r (tripleName P B C E D s r x) := by
  obtain ⟨t,ht⟩ := TraceP.least_exists ((V.const x).eq
    (triple_at_code P B C E (V.const D) (Num.const s) (Num.const r) (Num.norm (V.root M))))
    (triple_ordered.mp h)
  have e : tripleName P B C E D s r x = t :=
    pick_spec ht (fun _ h => anti (TraceP.Least.le h ht.1) (TraceP.Least.le ht h.1))
  exact e.symm ▸ ht.1

theorem triple_table_surjective {P : RawPlan M} {B C E D f : M.obj} {s r k : N M}
    (h : TripleTable P B C E D s r k f) :
    ∃ l : N M, lo l = k ∧ triplesAt P B C E D s r l = f ∧ Distinct P B C E D s l := by
  let g (i : N M) := tripleName P B C E D s r (read M f i.v)
  let l := tab k g
  have len : lo l = k := lo_tab _ _
  have re {i : N M} (hi : i < k) : look l i = g i :=
    look_tab (graph_exists (triple_name_code P B C E (V.const D) (Num.const s)
      (Num.const r) ((V.const f).rd (Num.norm (V.root M)).v))) hi
  have rd := triples_read P B C E D s r l
  have eq (i : N M) (hi : i < k) : read M f i.v =
      tripleAt P B C E D s r (look l i) := by
    rw [re hi]
    exact triple_name_exact (h.2.1 i.v hi)
  have on : IU311Internal.On M k.v (triplesAt P B C E D s r l) := by
    have on' := rd.1
    generalize eu : triplesAt P B C E D s r l = U at on' ⊢
    exact len ▸ on'
  have e : triplesAt P B C E D s r l = f := by
    apply IU311Internal.On.ext on h.1
    intro i hi
    let j : N M := ⟨i,IU311Internal.bounded_nat _ _ hi⟩
    have ri : asN M i = j := asN_v j
    have hi' : M.mem i (lo l).v := by rwa [len]
    rw [rd.2 i hi',ri]
    exact (eq (i:=j) hi).symm
  refine ⟨l,len,e,?_⟩
  intro i j hi hj ij same
  have hi' : i < k := by rwa [len] at hi
  have hj' : j < k := by rwa [len] at hj
  have ti := eq (i:=i) hi'
  have tj := eq (i:=j) hj'
  have keys := h.2.2 i.v j.v hi' hj' (fun e => ij (N.ext e))
  rw [ti,tj,tripleAt,tripleAt,key_of_ordered,key_of_ordered] at keys
  exact keys same

def recordAt (P : RawPlan M) (B C E D : M.obj) (s r t : N M) :=
  M.ordered (lo t).v (M.ordered (entry P B C E D r (lo (hi t)))
    (M.ordered (lo (hi (hi t))).v (triplesAt P B C E D s r (hi (hi t)))))

theorem record_at_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {s r t : Γ → N M}
    (dD : V A D) (ds : Num A s) (dr : Num A r) (dt : Num A t) :
    V A (fun x => recordAt P B C E (D x) (s x) (r x) (t x)) :=
  dt.lo.v.ord ((entry_code P B C E dD dr dt.hi.lo).ord
    (dt.hi.hi.lo.v.ord (triples_code P B C E dD ds dr dt.hi.hi)))

def LogicalRecord (P : RawPlan M) (B C E D : M.obj) (s r : N M) (x : M.obj) :=
  ∃ (m n : N M) (w : M.obj) (k : N M) (f : M.obj), Word (Alphabet P B C E D r) n w ∧
    TripleTable P B C E D s r k f ∧ x = M.ordered m.v (M.ordered (M.ordered n.v w) (M.ordered k.v f))

theorem encoded_record {P : RawPlan M} {B C E D x : M.obj} {s r : N M} :
    LogicalRecord P B C E D s r x ↔
      ∃ t, Distinct P B C E D s (hi (hi t)) ∧ x = recordAt P B C E D s r t := by
  constructor
  · rintro ⟨m,n,w,k,f,hw,hf,rfl⟩
    obtain ⟨len,wv⟩ := word_surjective hw
    obtain ⟨l,ll,lt,lk⟩ := triple_table_surjective hf
    refine ⟨cp m (cp (codeWord P B C E D r n w) l),?_ ,?_⟩
    · simpa only [hi_cp] using lk
    · simp only [recordAt,lo_cp,hi_cp,entry,len,wv,ll,lt]
  · rintro ⟨t,d,rfl⟩
    exact ⟨_,_,_,_,_,(word_at_spec P B C E D r _).1,triple_table_valid d,rfl⟩

/-- An actual countable successor record bank, containing precisely all
    ordinary labels and allowed distinct-key triples. This is constructed
    from ranks and the displayed alphabets, not a supplied completeness
    predicate about an alleged record bank. -/
theorem actual_successor_records (P : RawPlan M) (B C E D : M.obj) (s r : N M) :
    ∃ U : M.obj, ∀ z, M.mem z U ↔ LogicalRecord P B C E D s r z := by
  obtain ⟨Y,e⟩ := IU823FO.replace M.omega
    (record_at_code P B C E (V.const D) (Num.const s) (Num.const r) (Num.norm (V.root M)))
  let F (z : M.obj) := ∃ t : N M, Distinct P B C E D s (hi (hi t)) ∧
    z = recordAt P B C E D s r t
  have code : IU823FO.D (base M) F := by
    apply IU823FO.D.exN
    let t := Num.norm (V.last (base M))
    exact (distinct_code P B C E (V.const D) (Num.const s) t.hi.hi).and
      ((V.root M).up.eq (record_at_code P B C E (V.const D) (Num.const s) (Num.const r) t))
  refine ⟨IU311Internal.cut M Y F,fun z => (IU311Internal.mem_cut Y code z).trans ?_⟩
  exact ⟨fun h => encoded_record.mpr h.2,fun h => by
    obtain ⟨t,ht,he⟩ := encoded_record.mp h
    exact ⟨(e z).mpr ⟨t.v,t.ok,by simpa only [asN_v] using he⟩,t,ht,he⟩⟩


theorem no_triples {P : RawPlan M} {B C E D : M.obj} {s r : N M} :
    TripleTable P B C E D s r 0 M.empty := by
  have vac (x : M.obj) : ¬ M.mem x (0 : N M).v := by
    intro hx
    have o := IU311Internal.bounded_nat (0 : N M) x hx
    exact lt0 ⟨x,o⟩ hx
  refine ⟨?_,fun i hi => (vac i hi).elim,fun i _ hi => (vac i hi).elim⟩
  intro t
  exact ⟨fun h => (M.empty_spec t h).elim,fun ⟨i,h,_⟩ => (vac i h).elim⟩

/-- The start/continuation reserve can use every native main word and
    every numerical integer, without having to add a single key or
    triple to the existing countable successor roster. -/
theorem no_triples_record {P : RawPlan M} {B C E D w : M.obj} {s r : N M} {n : N M}
    (h : Word (Alphabet P B C E D r) n w) (m : N M) :
    LogicalRecord P B C E D s r
      (M.ordered m.v (M.ordered (M.ordered n.v w) (M.ordered (0 : N M).v M.empty))) :=
  ⟨m,n,w,0,M.empty,h,no_triples,rfl⟩

end IU4101SuccessorRecords
