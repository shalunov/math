module

public import InvariantsAndUniversality.Universality.RootValency.RootContext
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root
variable {V W : Type u}

/-- Subdivide each edge once, using one undirected midpoint. -/
abbrev DoubleVertex (G : SimpleGraph V) := V ⊕ G.edgeSet

def doubleSubdivision (G : SimpleGraph V) : SimpleGraph (DoubleVertex G) where
  Adj x y := match x, y with
    | .inl x, .inr e => x ∈ (e : Sym2 V)
    | .inr e, .inl x => x ∈ (e : Sym2 V)
    | _, _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact not_false⟩

def midpoint {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : G.edgeSet :=
  ⟨s(x,y), G.mem_edgeSet.mpr h⟩

@[simp] theorem double_adj_oo (G : SimpleGraph V) (x y : V) :
    ¬ (doubleSubdivision G).Adj (.inl x) (.inl y) := not_false

@[simp] theorem double_adj_mm (G : SimpleGraph V) (x y : G.edgeSet) :
    ¬ (doubleSubdivision G).Adj (.inr x) (.inr y) := not_false

@[simp] theorem double_adj_om {G : SimpleGraph V} (x : V) (e : G.edgeSet) :
    (doubleSubdivision G).Adj (.inl x) (.inr e) ↔ x ∈ (e : Sym2 V) := Iff.rfl

@[simp] theorem double_adj_mo {G : SimpleGraph V} (e : G.edgeSet) (x : V) :
    (doubleSubdivision G).Adj (.inr e) (.inl x) ↔ x ∈ (e : Sym2 V) := Iff.rfl

theorem double_adj_mid_left {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    (doubleSubdivision G).Adj (.inl x) (.inr <| midpoint h) :=
  Sym2.mem_mk_left x y

theorem double_adj_mid_right {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    (doubleSubdivision G).Adj (.inr <| midpoint h) (.inl y) :=
  Sym2.mem_mk_right x y

theorem midpoint_repr {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ (x y : V) (h : G.Adj x y), e = midpoint h := by
  obtain ⟨⟨x,y⟩, hxy⟩ := Sym2.mk_surjective (e : Sym2 V)
  change s(x,y) = (e : Sym2 V) at hxy
  have hadj : G.Adj x y := by rw [← G.mem_edgeSet, hxy]; exact e.property
  exact ⟨x,y,hadj,Subtype.ext hxy.symm⟩

noncomputable def doubleOldStar (G : SimpleGraph V) (x : V) :
    G.neighborSet x ≃ (doubleSubdivision G).neighborSet (.inl x) :=
  Equiv.ofBijective
    (fun y => ⟨.inr <| midpoint y.property, double_adj_mid_left y.property⟩)
    (by
      constructor
      · intro y z he
        have hh : s(x,y.val) = s(x,z.val) := by
          have hs := Sum.inr.inj (congrArg Subtype.val he)
          exact congrArg Subtype.val hs
        apply Subtype.ext
        rcases Sym2.eq_iff.mp hh with h | h
        · exact h.2
        · exact h.2.trans h.1
      · rintro ⟨y,hy⟩
        cases y with
        | inl v => exact False.elim hy
        | inr e =>
          have hmem : x ∈ (e : Sym2 V) := hy
          obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp hmem
          have hadj : G.Adj x v := G.mem_edgeSet.mp (hv ▸ e.property)
          refine ⟨⟨v,hadj⟩, Subtype.ext ?_⟩
          exact congrArg Sum.inr (Subtype.ext hv.symm))

theorem double_valency_old (G : SimpleGraph V) (x : V) :
    valency (doubleSubdivision G) (.inl x) = valency G x :=
  (Cardinal.mk_congr (doubleOldStar G x)).symm

private noncomputable def doubleMidStarAux {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    Fin 2 ≃ (doubleSubdivision G).neighborSet (.inr <| midpoint h) :=
  Equiv.ofBijective (fun i => if i.val = 0 then
      ⟨.inl x, Sym2.mem_mk_left x y⟩ else ⟨.inl y, Sym2.mem_mk_right x y⟩)
    (by
      classical
      constructor
      · intro i j he
        have he' := congrArg Subtype.val he
        apply Fin.ext
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · omega
        · simp [hi, hj, h.ne] at he'
        · simp [hi, hj, h.ne.symm] at he'
        · omega
      · rintro ⟨v,hv⟩
        cases v with
        | inr e => exact False.elim hv
        | inl z =>
          have hm : z ∈ s(x,y) := hv
          rcases Sym2.mem_iff.mp hm with hz | hz
          · exact ⟨0, Subtype.ext (by subst z; rfl)⟩
          · exact ⟨1, Subtype.ext (by subst z; rfl)⟩)

theorem double_valency_mid (G : SimpleGraph V) (e : G.edgeSet) :
    valency (doubleSubdivision G) (.inr e) = 2 := by
  obtain ⟨x,y,h,rfl⟩ := midpoint_repr e
  have he := Cardinal.mk_congr_lift (doubleMidStarAux h)
  simpa [valency] using he.symm

theorem mk_doubleSubdivision (G : SimpleGraph V) (h : ℵ₀ ≤ Cardinal.mk V) :
    Cardinal.mk (DoubleVertex G) = Cardinal.mk V := by
  have hd : Cardinal.mk G.edgeSet ≤ Cardinal.mk V := by
    calc
      Cardinal.mk G.edgeSet ≤ Cardinal.mk (Sym2 V) := Cardinal.mk_subtype_le _
      _ ≤ Cardinal.mk (V × V) := Cardinal.mk_le_of_surjective Sym2.mk_surjective
      _ = Cardinal.mk V := by
        rw [Cardinal.mk_prod, Cardinal.lift_id]
        exact Cardinal.mul_eq_self h
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact le_antisymm (by simpa [Cardinal.add_eq_self h] using add_le_add_right hd (Cardinal.mk V))
    (le_self_add)

def doubleEmbedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    doubleSubdivision G ↪g doubleSubdivision H where
  toFun := Sum.map f f.mapEdgeSet
  inj' := Sum.map_injective.mpr ⟨f.injective, f.mapEdgeSet.injective⟩
  map_rel_iff' := by
    rintro (x|e) (y|e')
    · rfl
    · change f x ∈ Sym2.map f e'.val ↔ x ∈ e'.val
      exact (Sym2.mem_map.trans ⟨fun ⟨z,hz,hf⟩ => (f.injective hf) ▸ hz,
        fun h => ⟨x,h,rfl⟩⟩)
    · change f y ∈ Sym2.map f e.val ↔ y ∈ e.val
      exact (Sym2.mem_map.trans ⟨fun ⟨z,hz,hf⟩ => (f.injective hf) ▸ hz,
        fun h => ⟨y,h,rfl⟩⟩)
    · rfl

theorem double_preservesValency {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (hv : PreservesValency G H f) :
    PreservesValency (doubleSubdivision G) (doubleSubdivision H) (doubleEmbedding f) := by
  intro x
  cases x with
  | inl v =>
    change valency (doubleSubdivision G) (.inl v) =
      valency (doubleSubdivision H) (.inl (f v))
    simpa [double_valency_old] using hv v
  | inr e =>
    change valency (doubleSubdivision G) (.inr e) =
      valency (doubleSubdivision H) (.inr (f.mapEdgeSet e))
    simp [double_valency_mid]

#print axioms double_valency_old
#print axioms double_valency_mid
#print axioms mk_doubleSubdivision
#print axioms double_preservesValency
end IU.Root
