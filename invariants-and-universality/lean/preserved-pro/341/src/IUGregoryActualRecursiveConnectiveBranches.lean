import IUGregoryActualCollectedRunChart

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawRunImage {D : Type u} (R : D→D→Prop) (g img : D) : Prop :=
  (∀ y,R y img→∃ x,RawRunValue R g x y) ∧
    ∀ i,R i g→∃ x y,ModelsSetPair R i x y ∧ R y img

theorem RawRunImage.exact {D : Type u} {R : D→D→Prop} {g img : D}
    (h : RawRunImage R g img) (v : D) :
    R v img ↔ ∃ x,RawRunValue R g x v := by
  constructor
  · exact h.1 v
  · rintro ⟨x,i,hi,hPair⟩
    obtain ⟨x',y',hPair',hv⟩ := h.2 i hi
    exact (hPair.components_unique hPair').2.symm ▸ hv

theorem RawRunImage.of_exact {D : Type u} {R : D→D→Prop} {children g img : D}
    (graph : RawRunGraphOn R children g)
    (h : ∀ v,R v img ↔ ∃ x,RawRunValue R g x v) : RawRunImage R g img := by
  refine ⟨fun v=>(h v).mp,?_⟩
  intro i hi
  obtain ⟨x,y,_,hPair⟩ := graph.1 i hi
  exact ⟨x,y,hPair,(h y).mpr ⟨x,i,hi,hPair⟩⟩

namespace DeltaFormula

def rawRunHasValue {n : ℕ} (g y : Fin n) : DeltaFormula n :=
  bExists g (fun up i => bindActualPair i (fun up' _ b => .equal b ((up' ∘ up) y)))

theorem realize_rawRunHasValue {D : Type u} (R : D → D → Prop)
    {n : ℕ} (g y : Fin n) (t : Fin n → D) :
    (rawRunHasValue g y).realize R t ↔ ∃ x, RawRunValue R (t g) x (t y) := by
  rw [rawRunHasValue,realize_bExists]
  unfold RawRunValue
  have e (i : D) :
      (bindActualPair (Fin.last n) (fun up' _ j =>
        DeltaFormula.equal j ((up' ∘ Fin.castSucc) y))).realize R (Fin.snoc t i) ↔
        ∃ a b, ModelsSetPair R i a b ∧ b=t y := by
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun _ b => b=t y) ?_).trans ?_
    · intro s x r b
      simp [DeltaFormula.realize,Function.comp_apply]
    · simp
  simp only [e]
  aesop

def rawRunRowInto {n : ℕ} (img i : Fin n) : DeltaFormula n :=
  bindActualPair i (fun up _ y => .mem y (up img))

theorem realize_rawRunRowInto {D : Type u} (R : D→D→Prop) {n : ℕ}
    (img i : Fin n) (t : Fin n → D) :
    (rawRunRowInto img i).realize R t ↔ ∃ x y, ModelsSetPair R (t i) x y ∧ R y (t img) := by
  unfold rawRunRowInto
  refine realize_bindActualPair_of_exactRead R _ _ _ (fun _ y => R y (t img)) ?_
  intro s x r y
  simp [DeltaFormula.realize]

def rawRunImage {n : ℕ} (g img : Fin n) : DeltaFormula n :=
  (bAll img (fun up y => rawRunHasValue (up g) y)).and
    (bAll g (fun up i => rawRunRowInto (up img) i))

def unaryRewriteF {n : ℕ} (tag x c g y w : Fin n) : DeltaFormula n :=
  bindActualPair x (fun up t b =>
    ((DeltaFormula.equal t (up tag)).and (singletonSet (up c) b)).and
    ((rawRunValue (up g) b (up w)).and (actualPair (up y) (up tag) (up w))))

def conjunctionRewriteF {n : ℕ} (tag x c g y w : Fin n) : DeltaFormula n :=
  ((actualPair x tag c).and (rawRunImage g w)).and (actualPair y tag w)


theorem realize_rawRunImage {D : Type u} (R : D→D→Prop) {n : ℕ}
    (g img : Fin n) (t : Fin n→D) :
    (rawRunImage g img).realize R t ↔ RawRunImage R (t g) (t img) := by
  simp [rawRunImage,RawRunImage,DeltaFormula.realize,realize_bAll,realize_rawRunHasValue,realize_rawRunRowInto]

theorem realize_unaryRewriteF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (tag x c g y w : Fin n) (t : Fin n→D) :
    (unaryRewriteF tag x c g y w).realize R t ↔
      ∃ b, ModelsSetPair R (t x) (t tag) b ∧ (∀ z,R z (t c) ↔ z=b) ∧
        RawRunValue R (t g) b (t w) ∧ ModelsSetPair R (t y) (t tag) (t w) := by
  unfold unaryRewriteF
  refine (realize_bindActualPair_of_exactRead R _ _ _
    (fun tg b=>(tg=t tag ∧ (∀ z,R z (t c) ↔ z=b)) ∧
      (RawRunValue R (t g) b (t w) ∧ ModelsSetPair R (t y) (t tag) (t w))) ?_).trans ?_
  · intro ss tg rr b
    simp [DeltaFormula.realize,realize_singletonSet,realize_rawRunValue,realize_actualPair]
  · constructor
    · rintro ⟨tg,b,hp,⟨rfl,hc⟩,hv,hy⟩
      exact ⟨b,hp,hc,hv,hy⟩
    · rintro ⟨b,hp,hc,hv,hy⟩
      exact ⟨t tag,b,hp,⟨rfl,hc⟩,hv,hy⟩

theorem realize_conjunctionRewriteF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (tag x c g y w : Fin n) (t : Fin n→D) :
    (conjunctionRewriteF tag x c g y w).realize R t ↔
      (ModelsSetPair R (t x) (t tag) (t c) ∧ RawRunImage R (t g) (t w)) ∧
        ModelsSetPair R (t y) (t tag) (t w) := by
  simp [conjunctionRewriteF,DeltaFormula.realize,realize_actualPair,realize_rawRunImage]

end DeltaFormula

/-- Genuine local unary witness from an actual dependency graph.
The exact child set keeps all unrelated chart rows out of this
one operation. Both negation and existential use this proof. -/
theorem actual_unary_rewrite_local_witness {D : Type u} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) {tag x b c g : D}
    (input : ModelsSetPair R x tag b) (children : ∀ z,R z c ↔ z=b)
    (graph : RawRunGraphOn R c g) :
    ∃ y w,(DeltaFormula.unaryRewriteF 0 1 2 3 4 5).realize R ![tag,x,c,g,y,w] := by
  obtain ⟨out,hout⟩ := graph.2 b ((children b).mpr rfl)
  obtain ⟨y,hy⟩ := pair tag out
  refine ⟨y,out,?_⟩
  exact (DeltaFormula.realize_unaryRewriteF R 0 1 2 3 4 5 ![tag,x,c,g,y,out]).mpr
    ⟨b,input,children,hout,hy⟩

/-- Genuine local conjunction output, whose child set is the
literal second projection of the actual dependency graph.
The output contains every mapped child and nothing else. -/
theorem actual_conjunction_rewrite_local_witness {D : Type u} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b)
    (sep : SeparatesBoundedPredicates R) (union : HasInternalUnion R)
    {tag x c g : D} (input : ModelsSetPair R x tag c) (graph : RawRunGraphOn R c g) :
    ∃ y w,(DeltaFormula.conjunctionRewriteF 0 1 2 3 4 5).realize R ![tag,x,c,g,y,w] := by
  obtain ⟨out,ho⟩ := actual_pair_second_projection_of_separation R sep union g
  have imageExact (v : D) : R v out ↔ ∃ x,RawRunValue R g x v := by
    constructor
    · intro hv
      obtain ⟨i,hi,x,hr⟩ := (ho v).mp hv
      exact ⟨x,i,hi,hr⟩
    · rintro ⟨x,i,hi,hr⟩
      exact (ho v).mpr ⟨i,hi,x,hr⟩
  obtain ⟨y,hy⟩ := pair tag out
  exact ⟨y,out,(DeltaFormula.realize_conjunctionRewriteF R 0 1 2 3 4 5 ![tag,x,c,g,y,out]).mpr
    ⟨⟨input,RawRunImage.of_exact graph imageExact⟩,hy⟩⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_unary_rewrite_local_witness
#print axioms InvariantsUniversality.GregoryFragment.actual_conjunction_rewrite_local_witness
