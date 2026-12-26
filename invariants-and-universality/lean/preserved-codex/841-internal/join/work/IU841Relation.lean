import IU841Game842

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

def Binary (A : M → M → Prop) :=
  ∀ {α : Type} {x y : (α → M) → M}, Form.V x → Form.V y →
    Form.P (fun v => A (x v) (y v))

theorem binaryOf {P : Set (M × M)} (hp : (Set.univ : Set M).Definable₂ Language.graph P) :
    Binary (fun x y => (x,y) ∈ P) := by
  obtain ⟨φ,hφ⟩ := hp
  intro α x y hx hy
  obtain ⟨t,ht⟩ := hx
  obtain ⟨s,hs⟩ := hy
  refine ⟨φ.subst ![t,s],Set.ext fun v => ?_⟩
  have h := Set.ext_iff.mp hφ (fun i => Term.realize v (![t,s] i))
  change (Term.realize v t, Term.realize v s) ∈ P ↔ φ.Realize _ at h
  rw [ht,hs] at h
  exact h.trans BoundedFormula.realize_subst.symm

theorem collect (h : d.ZF) (D : M) (B : M → Prop) (R : M → M → Prop)
    (hd : Binary R) (tot : ∀ i, E i D → ∃! y, R i y)
    (typed : ∀ i y, E i D → R i y → B y) :
    ∃ F, fn (el D) B F ∧ ∀ i y, ap F i y ↔ E i D ∧ R i y := by
  let P : Set (M × M) := {t | ∃ y, op t.1 y t.2 ∧ R t.1 y}
  have hp : (Set.univ : Set M).Definable₂ Language.graph P := by
    change Form.P (fun v : Fin 2 → M => ∃ y, op (v 0) y (v 1) ∧ R (v 0) y)
    apply Form.ex
    exact Form.both (Form.opDef (Form.varAt _) (Form.varAt _) (Form.varAt _))
      (hd (Form.varAt _) (Form.varAt _))
  obtain ⟨F,hF⟩ := h.replacement P hp D (by
    intro i hi
    obtain ⟨y,hy,uy⟩ := tot i hi
    obtain ⟨p,op⟩ := h.pairSet i y
    refine ⟨p,⟨y,op,hy⟩,?_⟩
    rintro q ⟨v,oq,hv⟩
    obtain rfl := uy v hv
    exact h.pairUnique oq op)
  have he : ∀ i y, ap F i y ↔ E i D ∧ R i y := by
    intro i y
    constructor
    · rintro ⟨p,hp,op⟩
      obtain ⟨j,hj,v,op',hv⟩ := (hF _).mp hp
      obtain ⟨rfl,rfl⟩ := opUnique op op'
      exact ⟨hj,hv⟩
    · rintro ⟨hi,hy⟩
      obtain ⟨p,op⟩ := h.pairSet i y
      exact ⟨p,(hF _).mpr ⟨i,hi,y,op,hy⟩,op⟩
  refine ⟨F,⟨?_,?_⟩,he⟩
  · intro p hp'
    obtain ⟨i,hi,y,op,hy⟩ := (hF p).mp hp'
    exact ⟨i,y,hi,typed i y hi hy,op⟩
  · intro i hi
    obtain ⟨y,hy,uy⟩ := tot i hi
    exact ⟨y,⟨typed i y hi hy,(he i y).mpr ⟨hi,hy⟩⟩,fun t ht => uy _ ((he i t).mp ht.2).2⟩

theorem swap (h : d.ZF) {f X Y : M} (hf : fn (el X) (el Y) f)
    (onto : ∀ y, E y Y → ∃! x, ap f x y) :
    ∃ g, fn (el Y) (el X) g ∧ ∀ x y, ap g y x ↔ ap f x y := by
  obtain ⟨g,hg,eg⟩ := collect h Y (el X) (fun y x => ap f x y)
    (fun hy hx => Form.apDef (Form.param _) hx hy) onto
    (fun _ _ _ t => (apTyped hf.1 t).1)
  exact ⟨g,hg,fun x y => (eg _ _).trans ⟨And.right,fun t => ⟨(apTyped hf.1 t).2,t⟩⟩⟩

end IU841.Link
