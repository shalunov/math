module
public import HolyBipartiteOrdinalExact
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section
open scoped Cardinal Classical
open Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev HolyOmega := Ordinal.omega0.{u}.ToType
abbrev HolyPrincipal (I : Type u) := I ×ₗ HolyOmega.{u}

def holyPrincipalPoint {I : Type u} (i : I) (n : HolyOmega.{u}) : HolyPrincipal I := toLex (i,n)

def holyBlockAnchor {I : Type u} (i : I) : HolyPrincipal I :=
  holyPrincipalPoint i (Ordinal.ToType.mk (⟨0,Ordinal.omega0_pos⟩ : Set.Iio (Ordinal.omega0.{u})))

theorem holyPrincipalPoint_strictMono {I : Type u} [LinearOrder I] (i : I) :
    StrictMono (holyPrincipalPoint i) := fun _ _ h => Prod.Lex.right _ h

def holyUncountableIncidence {I : Type u} [LinearOrder I] {c : Cardinal.{u}}
    (e : (I × Option I) ↪ c.ord.ToType) (p : HolyPrincipal I) (w : c.ord.ToType) : Prop :=
  ∃ i j, e (i,j) = w ∧
    ((ofLex p).1 = i ∨ ∃ k, j = some k ∧ i < k ∧ p = holyBlockAnchor k)

def holyUncountableGraph {I : Type u} [LinearOrder I] {c : Cardinal.{u}}
    (e : (I × Option I) ↪ c.ord.ToType) :=
  holyBipartite (holyUncountableIncidence e)

def holyPrincipalBlock {I : Type u} {c : Cardinal.{u}} (i : I) :
    Set (HolyPrincipal I ⊕ₗ c.ord.ToType) :=
  Set.range (fun n => holyLeft (holyPrincipalPoint i n))

theorem holyPrincipalBlock_type {I : Type u} [LinearOrder I] [WellFoundedLT I] {c : Cardinal.{u}}
    (i : I) : typeLT (holyPrincipalBlock (c:=c) i) = Ordinal.omega0.{u} :=
  (holy_type_range_strictMono (holyLeft_strictMono.comp (holyPrincipalPoint_strictMono i))).trans
    (Ordinal.type_toType _)

theorem holyUncountableIncidence_at {I : Type u} [LinearOrder I] {c : Cardinal.{u}}
    (e : (I × Option I) ↪ c.ord.ToType) (p : HolyPrincipal I) (i : I) (j : Option I) :
    holyUncountableIncidence e p (e (i,j)) ↔
      (ofLex p).1 = i ∨ ∃ k, j = some k ∧ i < k ∧ p = holyBlockAnchor k := by
  constructor
  · rintro ⟨i',j',h,hr⟩
    have hh := e.injective h
    have h₁ := congrArg Prod.fst hh
    have h₂ := congrArg Prod.snd hh
    change i' = i at h₁
    change j' = j at h₂
    subst i'; subst j'
    exact hr
  · intro h
    exact ⟨i,j,rfl,h⟩

theorem holyPrincipalBlock_iff {I : Type u} {c : Cardinal.{u}} (i : I) (p : HolyPrincipal I) :
    holyLeft (B:=c.ord.ToType) p ∈ holyPrincipalBlock i ↔ (ofLex p).1 = i := by
  constructor
  · rintro ⟨n,hn⟩
    exact (congrArg (fun p : HolyPrincipal I => (ofLex p).1) (holyLeft_injective hn)).symm
  · intro h
    exact ⟨(ofLex p).2,by cases p; cases h; rfl⟩

theorem holyUncountable_neighborhood_none {I : Type u} [LinearOrder I] {c : Cardinal.{u}}
    (e : (I × Option I) ↪ c.ord.ToType) (i : I) :
    (holyUncountableGraph e).neighborSet (holyRight (e (i,none))) = holyPrincipalBlock i := by
  rw [holyUncountableGraph,holyBipartite_right_neighbors]
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hh := (holyUncountableIncidence_at e p i none).mp hp
    exact (holyPrincipalBlock_iff _ _).mpr (hh.resolve_right (by rintro ⟨_,h,_⟩; cases h))
  · rintro ⟨n,rfl⟩
    exact ⟨holyPrincipalPoint i n,(holyUncountableIncidence_at e _ i none).mpr (Or.inl rfl),rfl⟩

theorem holyUncountable_neighborhood_some {I : Type u} [LinearOrder I] {c : Cardinal.{u}}
    (e : (I × Option I) ↪ c.ord.ToType) (i j : I) :
    (holyUncountableGraph e).neighborSet (holyRight (e (i,some j))) =
      if i < j then insert (holyLeft (holyBlockAnchor j)) (holyPrincipalBlock i) else holyPrincipalBlock i := by
  rw [holyUncountableGraph,holyBipartite_right_neighbors]
  ext x
  by_cases h : i < j
  · rw [ite_eq_left h]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain hh | ⟨k,hk,_,he⟩ := (holyUncountableIncidence_at e p i (some j)).mp hp
      · exact Set.mem_insert_of_mem _ ((holyPrincipalBlock_iff _ _).mpr hh)
      · cases hk
        exact Set.mem_insert_iff.mpr (Or.inl (congrArg holyLeft he))
    · intro hx
      rcases Set.mem_insert_iff.mp hx with hx | ⟨n,rfl⟩
      · subst x
        exact ⟨holyBlockAnchor j,(holyUncountableIncidence_at e _ i (some j)).mpr
          (Or.inr ⟨j,rfl,h,rfl⟩),rfl⟩
      · exact ⟨holyPrincipalPoint i n,(holyUncountableIncidence_at e _ i (some j)).mpr (Or.inl rfl),rfl⟩
  · rw [ite_eq_right h]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain hh | ⟨k,hk,hk',_⟩ := (holyUncountableIncidence_at e p i (some j)).mp hp
      · exact (holyPrincipalBlock_iff _ _).mpr hh
      · cases hk
        exact False.elim (h hk')
    · rintro ⟨n,rfl⟩
      exact ⟨holyPrincipalPoint i n,(holyUncountableIncidence_at e _ i (some j)).mpr (Or.inl rfl),rfl⟩

theorem holyBlockAnchor_above {I : Type u} [LinearOrder I] {c : Cardinal.{u}} {i j : I}
    (h : i < j) : ∀ x ∈ holyPrincipalBlock (c:=c) i, x < holyLeft (holyBlockAnchor j) := by
  rintro _ ⟨n,rfl⟩
  exact holyLeft_strictMono (Prod.Lex.left _ _ h)

theorem holyUncountable_neighborhood_some_type {I : Type u} [LinearOrder I] [WellFoundedLT I] {c : Cardinal.{u}}
    (e : (I × Option I) ↪ c.ord.ToType) {i j : I} (h : i < j) :
    typeLT ((holyUncountableGraph e).neighborSet (holyRight (e (i,some j)))) = Ordinal.omega0.{u}+1 := by
  rw [holyUncountable_neighborhood_some,ite_eq_left h,
    holy_top_insert_type _ _ (holyBlockAnchor_above h),holyPrincipalBlock_type]

theorem holyUncountable_block_order {I W : Type u} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder W] [WellFoundedLT W] {c : Cardinal.{u}}
    (e : (I × Option I) ↪ c.ord.ToType) {f : (HolyPrincipal I ⊕ₗ c.ord.ToType) ≃ W}
    (hf : HolyLoti (holyUncountableGraph e) f) :
    StrictMono (fun i => f (holyLeft (holyBlockAnchor i))) := by
  intro i j h
  let S := f '' holyPrincipalBlock (c:=c) i
  let y := f (holyLeft (holyBlockAnchor j))
  have he₀ := holyUncountable_neighborhood_none e i
  have he₁ := (holyUncountable_neighborhood_some e i j).trans (ite_eq_left h)
  have hS : typeLT S = Ordinal.omega0.{u} :=
    (holy_type_set_congr (congrArg (fun T => f '' T) he₀.symm)).trans
      ((hf _).trans ((holy_type_set_congr he₀).trans (holyPrincipalBlock_type i)))
  have hNew : typeLT (insert y S : Set W) = Ordinal.omega0.{u}+1 := by
    have hh := (congrArg (fun T => f '' T) he₁).trans (holy_image_insert _ _ _)
    exact (holy_type_set_congr hh.symm).trans ((hf _).trans (holyUncountable_neighborhood_some_type e h))
  have hy : y ∉ S := by
    rintro ⟨x,hx,he⟩
    exact (holyBlockAnchor_above h x hx).ne (f.injective he)
  have ht := holy_limit_insert_forces_last hy Ordinal.isSuccLimit_omega0 hS hNew
  exact ht _ ⟨_,⟨_,rfl⟩,rfl⟩

#print axioms holyUncountable_block_order
end
end IU.Root.Ch17.JointGroups
