import IUGregoryBorelForceCompiler
import IUGregoryActualDirectParserPhysicalSchema

open Set Function
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment

def Formula.rename : {n : ℕ} → Formula n → {m : ℕ} → (Fin n → Fin m) → Formula m
  | _, .equal i j, _, e => .equal (e i) (e j)
  | _, .relation l s, _, e => .relation l (e ∘ s)
  | _, .neg p, _, e => .neg (p.rename e)
  | _, .conjunction ps, _, e => .conjunction (fun i => (ps i).rename e)
  | _, .existsOne p, m, e => .existsOne (p.rename (Fin.snoc (Fin.castSucc ∘ e) (Fin.last m)))

theorem Formula.realize_rename {D : Type u} (R : RelationTape D)
    {n : ℕ} (p : Formula n) {m : ℕ} (e : Fin n → Fin m) (t : Fin m → D) :
    (p.rename e).realize R t ↔ p.realize R (t ∘ e) := by
  induction p generalizing m with
  | equal i j => rfl
  | relation l s => rfl
  | neg p ih => exact not_congr (ih e t)
  | conjunction ps ih => exact forall_congr' (fun i=>ih i e t)
  | existsOne p ih =>
    have he (a : D) : Fin.snoc t a ∘ Fin.snoc (Fin.castSucc ∘ e) (Fin.last m) =
        Fin.snoc (t ∘ e) a := by
      funext i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simp [Function.comp_apply]
      · simp [Function.comp_apply]
    exact exists_congr (fun a => (ih _ _).trans (by rw [he]))

def Formula.andTwo {n : ℕ} (p q : Formula n) : Formula n :=
  .conjunction (fun i=>if i=0 then p else q)

theorem Formula.realize_andTwo {D : Type u} (R : RelationTape D)
    {n : ℕ} (p q : Formula n) (t : Fin n → D) :
    (p.andTwo q).realize R t ↔ p.realize R t ∧ q.realize R t := by
  constructor
  · intro h
    exact ⟨by simpa [andTwo,realize] using h 0,by simpa [andTwo,realize] using h 1⟩
  · rintro ⟨hp,hq⟩ i
    change (if i=0 then p else q).realize R t
    by_cases hi : i=0 <;> simp [hi,hp,hq]

noncomputable def Formula.allIndexed {I : Type v} [Countable I]
    {n : ℕ} (p : I → Formula n) : Formula n :=
  .conjunction (fun k => match (Classical.choose (exists_surjective_nat (Option I))) k with
    | none => Formula.triv n
    | some i => p i)

theorem Formula.realize_allIndexed {D : Type u} (R : RelationTape D) {I : Type v}
    [Countable I] {n : ℕ} (p : I → Formula n) (t : Fin n → D) :
    (Formula.allIndexed p).realize R t ↔ ∀ i, (p i).realize R t := by
  let e := Classical.choose (exists_surjective_nat (Option I))
  have he : Surjective e := Classical.choose_spec (exists_surjective_nat (Option I))
  change (∀ j, (match e j with | none => Formula.triv n | some i => p i).realize R t) ↔ _
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := he (some i)
    simpa [hj] using h j
  · intro h j
    split
    · exact Formula.realize_triv R t
    · exact h _

noncomputable def Formula.someIndexed {I : Type v} [Countable I]
    {n : ℕ} (p : I → Formula n) : Formula n :=
  .neg (Formula.allIndexed (fun i=>.neg (p i)))

theorem Formula.realize_someIndexed {D : Type u} (R : RelationTape D) {I : Type v}
    [Countable I] {n : ℕ} (p : I → Formula n) (t : Fin n → D) :
    (Formula.someIndexed p).realize R t ↔ ∃ i, (p i).realize R t := by
  simp only [someIndexed,realize,realize_allIndexed,not_forall,not_not]

def Formula.allTuple : {n : ℕ} → Formula n → Formula 0
  | 0, p => p
  | _+1, p => allTuple p.allOne

theorem Formula.realize_allTuple {D : Type u} (R : RelationTape D)
    {n : ℕ} (p : Formula n) :
    p.allTuple.realize R (fun i=>Fin.elim0 i) ↔ ∀ t, p.realize R t := by
  induction n with
  | zero =>
    refine ⟨fun h t=>?_,fun h=>h _⟩
    have e : t = (fun i : Fin 0 => Fin.elim0 i) := funext (fun i=>Fin.elim0 i)
    rw [e]
    exact h
  | succ n ih =>
    simp only [allTuple,ih,Formula.allOne,Formula.realize,not_exists,not_not]
    exact ⟨fun h t=>(Fin.snoc_init_self t) ▸ h (Fin.init t) (t (Fin.last n)),
      fun h t a=>h (Fin.snoc t a)⟩

def Formula.someExtra {n : ℕ} (k : ℕ) (p : Formula (n+k)) : Formula n :=
  .neg (Formula.allExtra k (.neg p))

theorem Formula.realize_someExtra {D : Type u} (R : RelationTape D)
    {n : ℕ} (k : ℕ) (p : Formula (n+k)) (t : Fin n → D) :
    (Formula.someExtra k p).realize R t ↔ ∃ w, w ∘ Fin.castAdd k = t ∧ p.realize R w := by
  simp only [someExtra,Formula.realize,realize_allExtra,allSnoc_iff_extension,not_forall,not_not]
  exact ⟨by rintro ⟨w,e,h⟩; exact ⟨w,e,h⟩,by rintro ⟨w,e,h⟩; exact ⟨w,e,h⟩⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_rename
#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_allTuple
#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_someExtra
