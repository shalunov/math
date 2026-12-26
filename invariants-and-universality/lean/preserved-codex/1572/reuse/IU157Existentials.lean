module
public import IU157Reconstruct
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Corollary 15.7.2. Model completeness gives existential equivalents.
A finite part of the quantifier-free diagram suffices near each realizing
tuple. Compactness again reduces the resulting disjunction to a finite one. -/

@[expose] public section
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open scoped Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {L : Language.{u,u}} {T S : L.Theory} {α : Type*} {I : Type u}

/-- Compactness for formulas with one fixed requirement and shared free variables. -/
private theorem compact_exists (S : L.Theory) (φ : L.Formula α) (f : I → L.Formula α)
    (h : ∀ s : Finset I, ∃ M : IUModel S, ∃ v : α → M,
      φ.Realize v ∧ ∀ i ∈ s, (f i).Realize v) :
    ∃ M : IUModel S, ∃ v : α → M, φ.Realize v ∧ ∀ i, (f i).Realize v := by
  choose A v hp hv using h
  let D := Ultrafilter.of (atTop : Filter (Finset I))
  let X (i : Finset I) := (A i).Carrier
  let N := (D : Filter (Finset I)).Product X
  have hN : N ⊨ S := by
    refine ⟨fun ψ hψ => ?_⟩
    exact (Ultraproduct.sentence_realize (M := X) (u := D) ψ).mpr
      (Eventually.of_forall fun _ => Theory.realize_sentence_of_mem S hψ)
  let w (x : α) : N := ((fun i => v i x) : (D : Filter (Finset I)).Product X)
  have hw (ψ : L.Formula α) := Ultraproduct.realize_formula_cast (M := X) (u := D)
    ψ (fun x i => v i x)
  refine ⟨Theory.ModelType.of S N, w, (hw φ).mpr (Eventually.of_forall hp), fun i => ?_⟩
  apply (hw (f i)).mpr
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  exact (eventually_ge_atTop ({i} : Finset I)).mono fun s hs =>
    hv s i (Finset.singleton_subset_iff.mp hs)

/-- Otherwise the whole diagram embeds M into a companion model where
the image tuple fails the original formula, contradicting elementarity. -/
private theorem local_matrix (h : SemanticModelCompanion T S) {n : ℕ}
    (φ : L.Formula (Fin n)) (M : IUModel S) (x : Fin n → M) (hx : φ.Realize x) :
    ∃ q : L.Formula M, q.IsQF ∧ q.Realize (id : M → M) ∧
      ∀ (N : IUModel S) (v : M → N), q.Realize v → φ.Realize (v ∘ x) := by
  let J := {q : L.Formula M // q.IsQF ∧ q.Realize (id : M → M)}
  by_contra hn
  have hf (s : Finset J) : ∃ N : IUModel S, ∃ v : M → N,
      (φ.relabel x).not.Realize v ∧ ∀ i ∈ s, i.val.Realize v := by
    have hc : ∃ q : J, ∀ (N : IUModel S) (v : M → N), q.val.Realize v →
        ∀ i ∈ s, i.val.Realize v := by
      induction s using Finset.induction_on with
      | empty => exact ⟨⟨⊤,.top,by simp⟩,by simp⟩
      | @insert ψ s _ ih =>
        obtain ⟨q,hq⟩ := ih
        refine ⟨⟨ψ.val ⊓ q.val, ψ.property.1.inf q.property.1,
          Formula.realize_inf.mpr ⟨ψ.property.2,q.property.2⟩⟩, ?_⟩
        intro N v hv i hi
        obtain ⟨hψ,hq'⟩ := Formula.realize_inf.mp hv
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact hψ
        · exact hq N v hq' i hi
    obtain ⟨q,hq⟩ := hc
    by_contra hno
    refine hn ⟨q.val,q.property.1,q.property.2,fun N v hv => ?_⟩
    by_contra hp
    exact hno ⟨N,v,by simpa using hp,hq N v hv⟩
  obtain ⟨N,v,hneg,hv⟩ := compact_exists S (φ.relabel x).not (fun i : J => i.val) hf
  have agree (q : L.Formula M) (hq : q.IsQF) : q.Realize v ↔ q.Realize id := by
    refine ⟨fun hq' => ?_, fun he => hv ⟨q,hq,he⟩⟩
    by_contra he
    exact Formula.realize_not.mp (hv ⟨q.not,hq.not,Formula.realize_not.mpr he⟩) hq'
  let e : M ↪[L] N := {
    toFun := v
    inj' := fun a b hab => (agree ((Term.var a).equal (Term.var b))
      (.of_isAtomic (.equal _ _))).mp hab
    map_fun' := fun {_} f t => (agree ((Term.var (funMap f t)).equal (Term.func f (Term.var ∘ t)))
      (.of_isAtomic (.equal _ _))).mpr rfl
    map_rel' := fun {_} R t => agree (R.formula (Term.var ∘ t)) (.of_isAtomic (.rel _ _)) }
  obtain ⟨g,hg⟩ := h.elementary M N e
  have hp := (g.map_formula φ x).mpr hx
  rw [hg] at hp
  exact Formula.realize_not.mp hneg (Formula.realize_relabel.mpr hp)

variable {n : ℕ}
private def Piece (φ : L.Formula (Fin n)) : Prop :=
  ∃ (β : Type u) (_ : Finite β) (q : L.Formula (Fin n ⊕ β)), q.IsQF ∧ φ = q.iExs β

private theorem keep_qf {β : Type*} {l : ℕ} {q : L.BoundedFormula α l} (h : q.IsQF)
    (f : q.freeVarFinset → β) : (q.restrictFreeVar f).IsQF := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic ha =>
    cases ha with
    | equal => exact .of_isAtomic (.equal _ _)
    | rel => exact .of_isAtomic (.rel _ _)
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ _) (ih₂ _)

/-- Quantify the finitely many named elements, retaining the equality
constraints that bind the original tuple to its designated entries. -/
private theorem local_piece (h : SemanticModelCompanion T S)
    (φ : L.Formula (Fin n)) (M : IUModel S) (x : Fin n → M) (hx : φ.Realize x) :
    ∃ ψ : L.Formula (Fin n), Piece ψ ∧ ψ.Realize x ∧
      ∀ (N : IUModel S) (v : Fin n → N), ψ.Realize v → φ.Realize v := by
  obtain ⟨q,hq,ht,hall⟩ := local_matrix h φ M x hx
  let s := q.freeVarFinset ∪ Finset.univ.image x
  let j (a : q.freeVarFinset) : s := ⟨a,Finset.mem_union.mpr (.inl a.property)⟩
  let k (i : Fin n) : s := ⟨x i, Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem x (Finset.mem_univ _)))⟩
  let f : q.freeVarFinset → Fin n ⊕ s := Sum.inr ∘ j
  let eqn : Fin n → L.Formula (Fin n ⊕ s) := fun i =>
    (Term.var (Sum.inl i)).equal (Term.var (Sum.inr (k i)))
  have he : (Formula.iInf eqn).IsQF := by
    unfold Formula.iInf BoundedFormula.iInf
    suffices ∀ l : List (Fin n), ((l.map eqn).foldr (· ⊓ ·) ⊤).IsQF by exact this _
    intro l
    induction l with
    | nil => exact .top
    | cons i _ ih => exact BoundedFormula.IsQF.inf (.of_isAtomic (.equal _ _)) ih
  let p : L.Formula (Fin n ⊕ s) := q.restrictFreeVar f ⊓ Formula.iInf eqn
  refine ⟨p.iExs s, ⟨s, inferInstance,p,(keep_qf hq f).inf he,rfl⟩,?_,?_⟩
  · refine Formula.realize_iExs.mpr ⟨Subtype.val, Formula.realize_inf.mpr ⟨?_,?_⟩⟩
    · exact (BoundedFormula.realize_restrictFreeVar (φ := q) (f := f)
        (v := Sum.elim x (Subtype.val : s → M)) (xs := default) id fun _ => rfl).mpr ht
    · exact Formula.realize_iInf.mpr fun _ => rfl
  · intro N v hv
    obtain ⟨z,hz⟩ := Formula.realize_iExs.mp hv
    obtain ⟨hq',he'⟩ := Formula.realize_inf.mp hz
    let a (m : M) := if hm : m ∈ s then z ⟨m,hm⟩ else Classical.arbitrary N
    have ha (m : s) : a m = z m := by simp only [a,dite_eq_left m.property]
    have hv' : v = a ∘ x := funext fun i =>
      Eq.trans (show v i = z (k i) from Formula.realize_iInf.mp he' i) (ha (k i)).symm
    rw [hv']
    exact hall N a ((BoundedFormula.realize_restrictFreeVar (φ := q) (f := f)
      (v := Sum.elim v z) (xs := default) a fun m => (ha (j m)).symm).mp hq')

/-- Combine existential blocks using separate sets of bound variables. -/
private theorem disjoin {p q : L.Formula (Fin n)} (hp : Piece p) (hq : Piece q) :
    ∃ r : L.Formula (Fin n), Piece r ∧ ∀ (N : IUModel S) (v : Fin n → N),
      r.Realize v ↔ p.Realize v ∨ q.Realize v := by
  obtain ⟨A,hA,a,ha,rfl⟩ := hp
  obtain ⟨B,hB,b,hb,rfl⟩ := hq
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let i : Fin n ⊕ A → Fin n ⊕ (A ⊕ B) := Sum.map id Sum.inl
  let j : Fin n ⊕ B → Fin n ⊕ (A ⊕ B) := Sum.map id Sum.inr
  let c := a.relabel i ⊔ b.relabel j
  have hc : c.IsQF := (ha.relabel (Sum.inl ∘ i)).sup (hb.relabel (Sum.inl ∘ j))
  refine ⟨c.iExs _,⟨_,inferInstance,c,hc,rfl⟩,?_⟩
  intro N v
  simp only [Formula.realize_iExs,c,Formula.realize_sup,Formula.realize_relabel]
  have hi (w : A ⊕ B → N) : Sum.elim v w ∘ i = Sum.elim v (w ∘ Sum.inl) := by
    funext x; cases x <;> rfl
  have hj (w : A ⊕ B → N) : Sum.elim v w ∘ j = Sum.elim v (w ∘ Sum.inr) := by
    funext x; cases x <;> rfl
  simp only [hi,hj]
  constructor
  · rintro ⟨w,h|h⟩
    · exact .inl ⟨_,h⟩
    · exact .inr ⟨_,h⟩
  · rintro (⟨w,h⟩|⟨w,h⟩)
    · exact ⟨Sum.elim w (fun _ => Classical.arbitrary N),.inl h⟩
    · exact ⟨Sum.elim (fun _ => Classical.arbitrary N) w,.inr h⟩

private theorem exs_existential {l : ℕ} {p : L.BoundedFormula α l} (hp : p.IsExistential) :
    p.exs.IsExistential := by
  induction l with
  | zero => exact hp
  | succ _ ih => exact ih hp.ex

private theorem piece_ex {p : L.Formula (Fin n)} (hp : Piece p) : p.IsExistential := by
  obtain ⟨A,hA,q,hq,rfl⟩ := hp
  unfold Formula.iExs
  exact exs_existential (hq.relabel _).isExistential

/-- Every formula over a finite tuple has a single existential equivalent modulo S. -/
theorem SemanticModelCompanion.existentialEquivalents (h : SemanticModelCompanion T S) :
    HasExistentialEquivalents S := by
  intro n φ
  let J := {ψ : L.Formula (Fin n) // Piece ψ ∧
    ∀ (N : IUModel S) (v : Fin n → N), ψ.Realize v → φ.Realize v}
  by_contra hn
  have hf (s : Finset J) : ∃ N : IUModel S, ∃ v : Fin n → N,
      φ.Realize v ∧ ∀ i ∈ s, i.val.not.Realize v := by
    have hd : ∃ ψ : J, ∀ (N : IUModel S) (v : Fin n → N),
        ψ.val.Realize v ↔ ∃ i ∈ s, i.val.Realize v := by
      induction s using Finset.induction_on with
      | empty =>
        let p : L.Formula (Fin n ⊕ ULift.{u} Empty) := ⊥
        refine ⟨⟨p.iExs _,⟨_,inferInstance,p,.falsum,rfl⟩,?_⟩,?_⟩ <;> simp [p]
      | @insert i s _ ih =>
        obtain ⟨ψ,hψ⟩ := ih
        obtain ⟨ρ,hr,he⟩ := disjoin (S := S) i.property.1 ψ.property.1
        refine ⟨⟨ρ,hr,fun N v hv => ((he N v).mp hv).elim
          (i.property.2 N v) (ψ.property.2 N v)⟩,?_⟩
        intro N v
        exact (he N v).trans (by simp [hψ])
    obtain ⟨ψ,he⟩ := hd
    by_contra hno
    refine hn ⟨ψ.val,piece_ex ψ.property.1,fun M x => ⟨fun hx => ?_,ψ.property.2 M x⟩⟩
    by_contra hp
    exact hno ⟨M,x,hx,fun i hi => Formula.realize_not.mpr fun hr =>
      hp ((he M x).mpr ⟨i,hi,hr⟩)⟩
  obtain ⟨M,v,hv,hno⟩ := compact_exists S φ (fun i : J => i.val.not) hf
  obtain ⟨ψ,hp,hw,hi⟩ := local_piece h φ M v hv
  exact Formula.realize_not.mp (hno ⟨ψ,hp,hi⟩) hw

#print axioms SemanticModelCompanion.existentialEquivalents
end
end IU.Root.Ch17.JointGroups
