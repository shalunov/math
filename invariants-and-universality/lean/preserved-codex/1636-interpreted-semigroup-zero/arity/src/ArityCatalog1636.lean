import ArityMeasurable1636

/-! One internal family of decoders and its pullback along arbitrary
arity assignments. Repetitions and nonstandard arities are permitted. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names Steps
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

def CodedOperation {V : Ultra A} (I c : Obj V) :=
  ∃ X Y G, c = opair X (opair Y G) ∧ FunctionSet X I (reals V) ∧
    FunctionSet Y I (card V lam) ∧ TupleMap I X G ∧ RepresentsAll I (card V lam) X Y G

theorem SectionName.coded {I C : ∀ V : Ultra A, Obj V}
    (i : SectionName I) (c : SectionName C) :
    Local (fun V => CodedOperation (I V) (C V)) := by
  unfold CodedOperation
  have d : SectionName (fun V : Ultra A => card V lam) := raw (oname lam.ord)
  exact Local.ex fun x => Local.ex fun y => Local.ex fun g =>
    (c.equal ((raw x).ordered ((raw y).ordered (raw g)))).and (((raw x).arrows i re).and
      (((raw y).arrows i d).and ((i.tuple_map (raw x) (raw g)).and
        (i.represents d (raw x) (raw y) (raw g)))))

def MeasurableOperation {V : Ultra A} (I c : Obj V) :=
  ∃ X Y G, c = opair X (opair Y G) ∧ FunctionSet X I (reals V) ∧
    FunctionSet Y I (card V lam) ∧ TupleMeasurable I X G ∧ RepresentsAll I (card V lam) X Y G

theorem CodedOperation.measurable {I c : Obj U} (h : CodedOperation I c) :
    MeasurableOperation I c := by
  obtain ⟨X,Y,G,e,x,y,m,d⟩ := h
  exact ⟨X,Y,G,e,x,y,m.measurable,d⟩

def PositiveArities {V : Ultra A} (P : Obj V) :=
  ∀ i, i ∈ P ↔ ∃ n ∈ omega V, i = adj n n

def Catalogue (U : Ultra A) :=
  ∃ P C Q : Obj U, PositiveArities P ∧ Surj Q P C ∧ Listed C ∧
    (∀ i c, Edge Q i c → MeasurableOperation i c) ∧
    ∀ S a, Arr a S P → ∃ d, Arr d S C ∧ ∀ s i c,
      Edge a s i → Edge d s c → MeasurableOperation i c

def positiveName (n : ℕ) : Name A := vn (n+1)

theorem positive_list : Listing (listName positiveName : Name A) positiveName :=
  ⟨fun x => list_mem x positiveName,fun _ _ e =>
    finite_list.apart _ _ (fun h => e (Nat.succ.inj h))⟩

theorem positive_set (V : Ultra A) : PositiveArities (obj V (listName positiveName)) := by
  let S (W : Ultra A) (i : Obj W) := ∃ n ∈ omega W, i = adj n n
  let T (W : Ultra A) (n : Obj W) := adj n n ∈ obj W (listName positiveName)
  intro i
  constructor
  · refine Local.list (S := S) positiveName ?_ ?_ V i
    · intro a
      unfold S
      open SectionName in
        exact Local.ex fun n => ((raw n).belongs om).and
          ((raw a).equal ((raw n).insert (raw n)))
    · exact fun n W => ⟨_,numeral_mem W n,(adj_at W (vn n) (vn n)).symm⟩
  · rintro ⟨n,hn,rfl⟩
    refine Local.finite (S := T) (fun x => ((SectionName.raw x).insert (.raw x)).belongs
      (.raw (listName positiveName))) ?_ V n hn
    intro m W
    unfold T
    rw [adj_at]
    exact list_in positiveName m W

theorem catalogue {W : Name A} (h : NamedDecoder W) (V : Ultra A) : Catalogue V := by
  have step (n : ℕ) : ∃ c : Name A, ∀ U, CodedOperation (obj U (positiveName n)) (obj U c) := by
    obtain ⟨c,hc⟩ := Local.select (S := fun (U : Ultra A) c => CodedOperation (obj U (positiveName n)) c)
      (fun c => (SectionName.raw _).coded (.raw c))
    refine ⟨c,fun U => hc U ?_⟩
    obtain ⟨X,Y,G,x,y,m,d⟩ := internal_arities h U _ (numeral_mem U n)
    refine ⟨_,X,Y,G,rfl,?_⟩
    change FunctionSet X (obj U (insertTop (vn n) (vn n))) _ ∧ _
    simp only [positiveName,vn,← adj_at]
    exact ⟨x,y,m,d⟩
  choose c hc using step
  let q := zipName positiveName c
  have sur (U : Ultra A) := list_onto positive_list c U
  have read (i z : Obj V) (e : Edge (obj V q) i z) : MeasurableOperation i z := by
    let P (U : Ultra A) (a : Obj U) := ∀ b, Edge (obj U q) a b → CodedOperation a b
    apply CodedOperation.measurable
    refine Local.list (S := P) positiveName ?_ ?_ V i ((sur V).1.bounds e).1 z e
    · intro a
      unfold P
      open SectionName in
        exact Local.all fun b => ((raw q).edge (raw a) (raw b)).imp ((raw a).coded (raw b))
    · intro n U b hb
      rw [(sur U).1.unique hb (zip_point U positiveName c n)]
      exact hc n U
  refine ⟨_,_,_,positive_set V,sur V,listed_countable c V,read,?_⟩
  intro S a ha
  obtain ⟨d,hd,k⟩ := compose V ha (sur V).1
  refine ⟨d,hd,fun s i b ei eb => ?_⟩
  obtain ⟨z,_,ez⟩ := (sur V).1.value (ha.bounds ei).2
  rw [hd.unique eb (k _ _ _ ei ez)]
  exact read i z ez
end IU.Model1636.Extension
