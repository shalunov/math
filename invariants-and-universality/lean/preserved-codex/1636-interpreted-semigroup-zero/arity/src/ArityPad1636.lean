import ArityRel1636

/-! Extend a table by a fixed default, and pull its labels back along
an arbitrary internal injection. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {I K D J Y Z H T L R : Obj U}

theorem pad_along (h : Inj H Y Z) (t : Arr T Y R) {d : Obj U} (m : d ∈ R) :
    ∃ B, Arr B Z R ∧ ∀ a b z, Edge H a b → Edge T a z → Edge B b z := by
  obtain ⟨l,rfl⟩ := onto U H
  obtain ⟨r,rfl⟩ := onto U T
  obtain ⟨v,rfl⟩ := onto U d
  let Q (V : Ultra A) (x y : Obj V) :=
    (∀ a, Edge (obj V l) a x → Edge (obj V r) a y) ∧
    ((¬ ∃ a, Edge (obj V l) a x) → y = obj V v)
  have hl (x y : Name A) : Local (fun V => Q V (obj V x) (obj V y)) := by
    unfold Q
    open SectionName in
      exact (Local.all fun a => ((raw l).edge (raw a) (raw x)).imp
        ((raw r).edge (raw a) (raw y))).and
        ((Local.ex (S := fun V a => Edge (obj V l) a (obj V x)) fun a => (raw l).edge (raw a) (raw x)).neg.imp ((raw y).equal (raw v)))
  obtain ⟨B,s,e⟩ := Local.relation (Q := Q) hl U Z R
  have graph (a b z) (ha : Edge (obj U l) a b) (hz : Edge (obj U r) a z) :
      Edge B b z := by
    refine (e ..).mpr ⟨(h.1.bounds ha).2,(t.bounds hz).2,fun w hw => ?_,
      fun ne => (ne ⟨a,ha⟩).elim⟩
    rw [h.2 w (h.1.bounds hw).1 a (h.1.bounds ha).1 b hw ha];exact hz
  refine ⟨B,⟨s,?_⟩,graph⟩
  intro b hb
  by_cases ex : ∃ a, Edge (obj U l) a b
  · obtain ⟨a,ha⟩ := ex
    obtain ⟨z,hz,ez⟩ := t.value (h.1.bounds ha).1
    exact ⟨z,⟨hz,graph _ _ _ ha ez⟩,fun _ hy => t.unique (((e ..).mp hy.2).2.2.1 a ha) ez⟩
  · exact ⟨_,⟨m,(e ..).mpr ⟨hb,m,fun a ha => (ex ⟨a,ha⟩).elim,fun _ => rfl⟩⟩,
      fun _ hy => ((e ..).mp hy.2).2.2.2 ex⟩

theorem lift_product (h : Arr J K D) (I : Obj U) :
    ∃ F, Arr F (product I K) (product I D) ∧
      ∀ i ∈ I, ∀ a b, Edge J a b → Edge F (opair i a) (opair i b) := by
  obtain ⟨j,rfl⟩ := onto U J
  let Q (V : Ultra A) (x y : Obj V) := ∃ i a b,
    x = opair i a ∧ y = opair i b ∧ Edge (obj V j) a b
  have hl (x y : Name A) : Local (fun V => Q V (obj V x) (obj V y)) := by
    unfold Q
    open SectionName in
      exact Local.ex fun i => Local.ex fun a => Local.ex fun b =>
        ((raw x).equal ((raw i).ordered (raw a))).and
          (((raw y).equal ((raw i).ordered (raw b))).and ((raw j).edge (raw a) (raw b)))
  obtain ⟨F,s,e⟩ := Local.relation (Q := Q) hl U (product I K) (product I D)
  have graph (i) (hi : i ∈ I) (a b) (he : Edge (obj U j) a b) :
      Edge F (opair i a) (opair i b) :=
    (e ..).mpr ⟨(pair_iff U ..).mpr ⟨hi,(h.bounds he).1⟩,
      (pair_iff U ..).mpr ⟨hi,(h.bounds he).2⟩,i,a,b,rfl,rfl,he⟩
  refine ⟨F,⟨s,?_⟩,graph⟩
  intro x hx
  obtain ⟨i,hi,a,ha,rfl⟩ := (prod_iff U ..).mp hx
  obtain ⟨b,hb,eb⟩ := h.value ha
  refine ⟨_,⟨(pair_iff U ..).mpr ⟨hi,hb⟩,graph i hi a b eb⟩,fun y hy => ?_⟩
  obtain ⟨k,u,v,q,rfl,hv⟩ := ((e ..).mp hy.2).2.2
  obtain ⟨rfl,rfl⟩ := (opair_eq U).mp q
  rw [h.unique hv eb]
end IU.Model1636.Extension
