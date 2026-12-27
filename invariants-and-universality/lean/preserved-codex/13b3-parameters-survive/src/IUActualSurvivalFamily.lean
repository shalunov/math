import IUActualSurvivalTables
import IUActualRelativeDefFamily

/-!
# Uniform relative Def inside a transitive model with elementary covers

For fixed D and P, one elementary transitive E contains both. Every
definition using parameters from D translates to a definition over E.
A guarded trace exists in X by Separation, and elementarity reflects a
witness back into E. Separation on E then collects the entire family.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
namespace Inner
open FirstOrder FirstOrder.Language Mark
open Relative (language structureOn DefinableOver Elementary extensionFormula)
universe u
attribute [local instance] structureOnX

theorem realize_extensionFormula {n : ℕ} (W : World.{u}) (test : language.Formula (Fin (n+1)))
    (s : W.X) (p : Fin n → ↥W.X) :
    (extensionFormula test).Realize (Fin.cons s p) ↔
      ∀ z : W.X, z.val ∈ s.val ↔ test.Realize (Fin.cons z p) := by
  let arg : Fin (n+1) → Fin (n+1) ⊕ Fin 1 :=
    Fin.cons (.inr 0) (fun i => .inl i.succ)
  have e (v : Fin 1 → ↥W.X) :
      Sum.elim (Fin.cons s p) v ∘ arg = Fin.cons (v 0) p := by
    funext i
    cases i using Fin.cases <;> simp [arg]
  rw [extensionFormula,Formula.realize_iAlls]
  simp only [Formula.realize_iff,Formula.realize_rel₂,Formula.realize_relabel]
  constructor
  · intro h z
    have hz := h (fun _ => z)
    rw [e] at hz
    exact hz
  · intro h v
    rw [e]
    exact h (v 0)

/-- Free coordinates are the proposed family, its domain and the predicate. -/
def relativeDefFamilyFormula : language.Formula (Fin 3) :=
  extensionFormula (n := 2) relativeDefMember.{u}

namespace World
variable (W : World.{u})

/-- Any such elementary cover works uniformly, even when D is empty.
The formula used for reflection explicitly guards the input by D. -/
theorem reflected_subset {E : ZFSet.{u}} (tr : E.IsTransitive) (e : Elementary W.A E W.A W.X)
    (D P : W.X) (hd : D.val ∈ E) (hp : P.val ∈ E)
    {z : ZFSet.{u}} (hz : DefinableOver P.val D.val z) : z ∈ E := by
  let := structureOn W.A E
  have sub := hz.1
  obtain ⟨_,n,φ,p,t⟩ := DefinableOver.guard_in_transitive tr W.A ⟨D.val,hd⟩ ⟨P.val,hp⟩ hz
  let h := e.choose
  let q := inclusion h ∘ p
  let v : Fin (n+1) → ↥W.X := Fin.cons D q
  have hv (j : Fin (n+1)) : (v j).val ∈ E := by
    cases j using Fin.cases with
    | zero => exact hd
    | succ j =>
      unfold v
      rw [Fin.cons_succ]
      exact (p j).prop
  let ψ := Relative.Schemas.restricted φ
  have test (y : W.X) :
      (extensionFormula ψ).Realize (Fin.cons y v) ↔
      ∀ x : W.X, x.val ∈ y.val ↔ x.val ∈ D.val ∧ φ.Realize (Fin.cons x q) := by
    refine (realize_extensionFormula W ψ y v).trans ?_
    exact forall_congr' fun x => iff_congr Iff.rfl (Relative.Schemas.realize_restricted W.A φ x D q)
  obtain ⟨s,hs⟩ := W.separation D q φ
  obtain ⟨y,hy,ty⟩ := Relative.Schemas.witness e (extensionFormula ψ) v hv ⟨s,(test s).mpr hs⟩
  have read (x : E) : x.val ∈ y.val ↔ x.val ∈ D.val ∧ x.val ∈ z := by
    refine ((test y).mp ty (inclusion h x)).trans (and_congr_right fun _ => ?_)
    have a := e.choose_spec φ (Fin.cons x p)
    rw [Fin.comp_cons] at a
    exact a.trans (t x).symm
  have eq : y.val = z := by
    apply ZFSet.ext
    intro x
    exact ⟨fun hx => ((read ⟨x,tr.mem_trans hx hy⟩).mp hx).2,
      fun hx => (read ⟨x,tr.mem_trans (sub hx) hd⟩).mpr ⟨sub hx,hx⟩⟩
  exact eq ▸ hy

/-- The cover does not depend on the syntax, arity or parameters. -/
theorem relativeDefFamilyBound (D P : W.X) :
    ∃ E ∈ W.X, ∀ z : ZFSet.{u}, DefinableOver P.val D.val z → z ∈ E := by
  obtain ⟨E,hE,tr,hd,hp,e⟩ := W.cover D.prop P.prop
  exact ⟨E,hE,fun _ hz => W.reflected_subset tr e D P hd hp hz⟩

theorem relativeDefinableOver_mem (D P : W.X)
    {z : ZFSet.{u}} (hz : DefinableOver P.val D.val z) : z ∈ W.X := by
  obtain ⟨E,hE,bound⟩ := W.relativeDefFamilyBound D P
  exact W.tr.mem_trans (bound z hz) hE

/-- The family is a single internal set with an external membership iff. -/
theorem relativeDefFamily (D P : W.X) :
    ∃! s : W.X, ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver P.val D.val z := by
  obtain ⟨E,hb,bound⟩ := W.relativeDefFamilyBound D P
  obtain ⟨s,hs⟩ := W.separation
    ⟨_,hb⟩ (m := 2) ![D,P] relativeDefMember.{u}
  have test (z : W.X) : z.val ∈ s.val ↔
      z.val ∈ E ∧ DefinableOver P.val D.val z.val :=
    (hs z).trans (and_congr_right fun _ => W.realize_relativeDefMember z D P)
  have spec (z : ZFSet.{u}) : z ∈ s.val ↔ DefinableOver P.val D.val z := by
    constructor
    · intro h
      exact ((test ⟨_,W.tr.mem_trans h s.property⟩).mp h).2
    · intro h
      have hz := bound z h
      exact (test ⟨_,W.tr.mem_trans hz hb⟩).mpr ⟨hz,h⟩
  exact ⟨s,spec,fun t ht => Subtype.ext (ZFSet.ext fun z => (ht z).trans (spec z).symm)⟩

/-- For an internal family s, both sides of the elementwise test have
support in X. On the right this follows from the one common elementary cover. -/
theorem relativeDefFamily_all (s D P : W.X) :
    (∀ z : W.X, z.val ∈ s.val ↔ DefinableOver P.val D.val z.val) ↔
      ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver P.val D.val z := by
  refine ⟨?_,fun h z => h z.val⟩
  obtain ⟨_,hb,bound⟩ := W.relativeDefFamilyBound D P
  intro h z
  exact ⟨fun hz => (h ⟨_,W.tr.mem_trans hz s.property⟩).mp hz,
    fun hz => (h ⟨_,W.tr.mem_trans (bound z hz) hb⟩).mpr hz⟩

theorem realize_relativeDefFamilyFormula (s D P : W.X) :
    relativeDefFamilyFormula.{u}.Realize ![s,D,P] ↔
      ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver P.val D.val z := by
  refine (realize_extensionFormula (n := 2) W relativeDefMember.{u} s ![D,P]).trans ?_
  refine Iff.trans ?_ (W.relativeDefFamily_all s D P)
  exact forall_congr' fun z => iff_congr Iff.rfl (W.realize_relativeDefMember z D P)

theorem unique_relativeDefFamilyFormula (D P : W.X) :
    ∃! s : W.X, relativeDefFamilyFormula.{u}.Realize ![s,D,P] := by
  obtain ⟨s,hs,uniq⟩ := W.relativeDefFamily D P
  exact ⟨s,(W.realize_relativeDefFamilyFormula s D P).mpr hs,
    fun t ht => uniq t ((W.realize_relativeDefFamilyFormula t D P).mp ht)⟩

end World
end Inner
end IU.CardinalFoundation.Survival
