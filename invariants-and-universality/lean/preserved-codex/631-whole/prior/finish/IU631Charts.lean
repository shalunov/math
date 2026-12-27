import IU631Conclusion
import IU632Data
open IU823 IU631
open IU823FO (Model)
open IU631FO (Iso)
open ZFSet (pair)
open InvariantsUniversality.Chapter6
noncomputable section
namespace IU631Final
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
universe u v w
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
variable {α : Type v} {β : Type w} {A : Box Z α} {B : Box Z β}
variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ L} {n : ℕ}


structure Chart (I : Iso M Z) (A : Box Z α) (s : M.obj) where
  c : α → M.obj
  injective : Function.Injective c
  exact : ∀ x, M.mem x s ↔ ∃ a, x = c a
  val : V A (fun a => I.out (c a))

variable {I : Iso M Z} {s t : M.obj}

namespace Chart
theorem inside (D : Chart I A s) (x : α) : M.mem (D.c x) s :=
  (D.exact _).mpr ⟨x,rfl⟩

def direct (I : Iso M Z) (A : Box Z α) (inj : Function.Injective A.c) :
    Chart I A (I.inn A.ok) where
  c x := I.inn (A.mem x)
  injective := fun a b e => inj (by dsimp only at e; rw [← I.back (A.mem a),← I.back (A.mem b),e])
  exact x := by
    rw [I.elem,I.back,A.spec]
    exact ⟨fun ⟨a,e⟩ => ⟨a,I.inj (e.symm.trans (I.back _).symm)⟩,
      by rintro ⟨a,rfl⟩; exact ⟨a,(I.back _).symm⟩⟩
  val := (V.self A).congr fun _ => (I.back _).symm

theorem range [Small.{0} α] (D : Chart I A s) {S : Set α} (hs : Full A S) :
    ∃ R g, (∀ x, M.mem x R ↔ ∃ a ∈ S, x = D.c a) ∧
      (∀ p, M.mem p g → ∃ x y, M.mem x s ∧ M.mem y R ∧ p = M.ordered x y) ∧
      (∀ x, M.mem x s → ∃! y, M.mem y R ∧ M.mem (M.ordered x y) g) ∧
      (∀ y, M.mem y R → ∃! x, M.mem x s ∧ M.mem (M.ordered x y) g) := by
  obtain ⟨e,ve,inj,rfl⟩ := hs
  have v := D.val.comp (r:=e) ve
  let R := I.inn v.image
  let g := I.inn (D.val.pairing v).image
  have mem (x) : M.mem x R ↔ ∃ a, x = D.c (e a) := by
    unfold R
    rw [I.elem,I.back,ZFSet.mem_range]
    exact exists_congr fun _ => I.inj.eq_iff.trans eq_comm
  have spec (p) : M.mem p g ↔ ∃ a, p = M.ordered (D.c a) (D.c (e a)) := by
    unfold g
    rw [I.elem,I.back,ZFSet.mem_range]
    apply exists_congr
    intro a
    rw [← I.ordered,I.inj.eq_iff,eq_comm]
  refine ⟨R,g,?_,?_,?_,?_⟩
  · intro x
    rw [mem]
    exact ⟨fun ⟨a,h⟩ => ⟨_,⟨a,rfl⟩,h⟩,by rintro ⟨_,⟨a,rfl⟩,h⟩; exact ⟨_,h⟩⟩
  · intro p hp
    obtain ⟨a,rfl⟩ := (spec _).mp hp
    exact ⟨_,_,D.inside a,(mem _).mpr ⟨a,rfl⟩,rfl⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := (D.exact _).mp hx
    refine ⟨_,⟨(mem _).mpr ⟨a,rfl⟩,(spec _).mpr ⟨a,rfl⟩⟩,?_⟩
    rintro y ⟨_,hy⟩
    obtain ⟨b,eq⟩ := (spec _).mp hy
    obtain ⟨u,l⟩ := IU823FO.op_inj (M:=M) eq
    rwa [D.injective u]
  · intro y hy
    obtain ⟨a,rfl⟩ := (mem _).mp hy
    refine ⟨_,⟨D.inside a,(spec _).mpr ⟨a,rfl⟩⟩,?_⟩
    rintro x ⟨_,hx⟩
    obtain ⟨b,eq⟩ := (spec _).mp hx
    obtain ⟨u,l⟩ := IU823FO.op_inj (M:=M) eq
    rwa [inj (D.injective l)]

theorem decode (D : Chart I A s) {R g : M.obj}
    (sub : M.sub R s)
    (f : ∀ x, M.mem x s → ∃! y, M.mem y R ∧ M.mem (M.ordered x y) g)
    (k : ∀ y, M.mem y R → ∃! x, M.mem x s ∧ M.mem (M.ordered x y) g) :
    Full A {a | M.mem (D.c a) R} := by
  have ex (a) : ∃ b, M.mem (D.c b) R ∧ M.mem (M.ordered (D.c a) (D.c b)) g := by
    obtain ⟨y,⟨hy,he⟩,_⟩ := f _ (D.inside a)
    obtain ⟨b,rfl⟩ := (D.exact _).mp (sub _ hy)
    exact ⟨b,hy,he⟩
  choose e he using ex
  refine ⟨e,?_,?_,?_⟩
  · apply V.of_def (r:=e) A
    have v := D.val.comp (r:=Prod.snd) (V.snd A A)
    apply ((v.mem (V.const (I.inside R))).and
      (((D.val.up A).pairing v).mem (V.const (I.inside g)))).congr
    rintro ⟨a,b⟩
    dsimp only
    rw [← I.ordered,← I.elem,← I.elem]
    refine ⟨fun h => congrArg _ (D.injective ((f _ (D.inside a)).unique h (he a))),?_⟩
    intro eq
    obtain ⟨_,_,spec⟩ := D.val
    have eq' := (spec b _).mp (eq.symm ▸ (spec (e a) _).mpr rfl)
    rw [← I.inj eq']
    exact he a
  · intro a b eq
    exact D.injective ((k _ (he b).1).unique ⟨D.inside a,eq ▸ (he a).2⟩
      ⟨D.inside b,(he b).2⟩)
  · ext b
    constructor
    · rintro ⟨a,rfl⟩
      exact (he a).1
    · intro hb
      obtain ⟨x,⟨hx,ed⟩,_⟩ := k _ hb
      obtain ⟨a,rfl⟩ := (D.exact _).mp hx
      exact ⟨a,D.injective ((f _ (D.inside a)).unique (he a) ⟨hb,ed⟩)⟩
end Chart

end IU631Final
