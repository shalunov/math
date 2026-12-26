import IU1643NamesBack

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL InvariantsUniversality.Chapter1
variable {D : Book} {M : Set V} {G : Set P}

def imageV (α : Type) := ZFSet.range (encode α)
def num (x y : ℕ) := ZFSet.pair (encode ℕ x) (encode ℕ y)
def coord (n : ℕ) (j : H n) (x : L n) := ZFSet.pair (encode _ j) (encode _ x)

def digitCode (i : I) :=
  ZFSet.range (fun t : {t : ℕ × ℕ × P // Digit i t.1 t.2.2 t.2.1} =>
    ZFSet.pair (num t.val.1 t.val.2.1) (encode P t.val.2.2))

theorem holds_digit (i : I) (n m : ℕ) :
    Holds G (digitCode i) (num n m) ↔ ∃ p ∈ G, Digit i n p m := by
  simp only [Holds,Has,digitCode,ZFSet.mem_range,num,ZFSet.pair_inj,(encode _).injective.eq_iff]
  constructor
  · rintro ⟨p,hp,t,⟨rfl,rfl⟩,rfl⟩
    exact ⟨_,hp,t.property⟩
  · rintro ⟨p,hp,hd⟩
    exact ⟨p,hp,⟨(n,m,p),hd⟩,⟨rfl,rfl⟩,rfl⟩

def catalogCode (n : ℕ) (C : V) :=
  ZFSet.range (fun t : {t : H n × L n × P // encode P t.2.2 ∈ lookup C t.1 t.2.1} =>
    ZFSet.pair (coord n t.val.1 t.val.2.1) (encode P t.val.2.2))

theorem holds_catalog (n : ℕ) (C : V) (j : H n) (x : L n) :
    Holds G (catalogCode n C) (coord n j x) ↔ ∃ p ∈ G, encode P p ∈ lookup C j x := by
  simp only [Holds,Has,catalogCode,ZFSet.mem_range,coord,ZFSet.pair_inj,(encode _).injective.eq_iff]
  constructor
  · rintro ⟨p,hp,t,⟨rfl,rfl⟩,rfl⟩
    exact ⟨_,hp,t.property⟩
  · rintro ⟨p,hp,hd⟩
    exact ⟨p,hp,⟨(j,x,p),hd⟩,⟨rfl,rfl⟩,rfl⟩

local instance : Nonempty I := mk_ne_zero_iff.mp (by
  rw [label_card]; exact ((aleph_pos _).trans (lt_succ _)).ne')

def extraRule (l : List V) : Set V :=
  ⋃ n : ℕ, {encode ℕ n, imageV ℕ, imageV A, imageV I, imageV (L n), imageV (L (n+1)),
    imageV (H n), digitCode (decode I (l.getD 0 ∅)), catalogCode n (l.getD 0 ∅)}

theorem extra_small : FiniteArity extraRule := by
  intro l
  apply Set.countable_iUnion
  intro n
  repeat' apply Set.Countable.insert
  exact Set.countable_singleton _

/-- All codes of the finitely many ground domains and their products
needed for the comparison of the actual evaluated sets. -/
structure Domains (M : Set V) : Prop where
  nat : ∀ n, encode ℕ n ∈ M
  real : (imageV ℕ).prod (imageV ℕ) ∈ M
  fam : (imageV A).prod ((imageV ℕ).prod (imageV ℕ)) ∈ M
  lower : ∀ n, imageV (L n) ∈ M
  maps : ∀ n, (imageV (L n)).prod (imageV (L (n+1))) ∈ M
  cols : ∀ n, (imageV (H n)).prod (imageV (L n)) ∈ M
  digits : ∀ i ∈ Trace M I, digitCode i ∈ M
  catalogs : ∀ n C, C ∈ M → catalogCode n C ∈ M

def prodRule (l : List V) : Set V := {ZFSet.prod (l.getD 0 ∅) (l.getD 1 ∅)}

theorem domains (cl : ClosedUnder M extraRule) (pr : ClosedUnder M prodRule) : Domains M := by
  have prod {x y : V} (hx : x ∈ M) (hy : y ∈ M) : x.prod y ∈ M :=
    pr [x,y] (by simp [elem,hx,hy]) rfl
  have a (n : ℕ) := Set.iUnion_subset_iff.mp (cl [] (by simp [elem])) n
  have e (n : ℕ) := Set.insert_subset_iff.mp (a n)
  have b : imageV ℕ ∈ M := (e 0).2 (Or.inl rfl)
  have d (n : ℕ) : imageV (L n) ∈ M := (e n).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have c (n : ℕ) : imageV (H n) ∈ M :=
    (e n).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  refine ⟨fun n => (e n).1,prod b b,prod ((e 0).2 (Or.inr (Or.inl rfl))) (prod b b),d,
    fun n => prod (d n) (d _),fun n => prod (c n) (d n),?_,?_⟩
  · intro i hi
    change encode _ i ∈ M at hi
    have u := Set.iUnion_subset_iff.mp (cl [encode _ i] (by simp [elem,hi])) 0
    simp only [Set.insert_subset_iff,List.getD_cons_zero,decode_encode] at u
    exact u.2.2.2.2.2.2.2.1
  · intro n C hC
    have u := Set.iUnion_subset_iff.mp (cl [C] (by simp [elem,hC])) n
    exact u (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))

def UncollapsedGraph (M : Set V) (Z : V) (x : A) (u : ℕ → ℕ) :=
  ∀ n m, πM M (key x n m) ∈ Z ↔ u n = m

variable (g : Ground D M G)

def ExtensionBounds : Prop :=
  ∀ Z ∈ extensionM g, ∃ Y ∈ extensionM g, ∃ v : ℕ → ℕ,
    (∀ n m, πM M (num n m) ∈ Y ↔ v n = m) ∧
    ∀ x ∈ Trace M A, ∀ u, UncollapsedGraph M Z x u → printedEventuallyDominated u v

theorem extension_bounds (d : Domains M) (a : AllFamilies D M G) : ExtensionBounds g := by
  intro Z hz
  obtain ⟨R,hR,e⟩ := extension_graphs g d.fam hz
  obtain ⟨i,hi,v,hv,w⟩ := a R hR
  obtain ⟨Y,hY,t⟩ := from_ground_graph g d.real (d.digits i hi)
  refine ⟨Y,hY,v,?_,?_⟩
  · intro n m
    have hmem : num n m ∈ (imageV ℕ).prod (imageV ℕ) :=
      ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range_self _,ZFSet.mem_range_self _⟩
    rw [t (num n m) (pair_in g (d.nat n) (d.nat m)),and_iff_right hmem,holds_digit]
    obtain ⟨p,hp,b⟩ := hv n
    constructor
    · rintro ⟨q,hq,u⟩
      exact agreement (f := genericName D i) g.generic hp hq b u
    · rintro rfl
      exact ⟨p,hp,b⟩
  · intro x hx u hu
    apply w x hx u
    intro n m
    have k : key x n m ∈ (imageV A).prod ((imageV ℕ).prod (imageV ℕ)) :=
      ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range_self _,ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_range_self _,ZFSet.mem_range_self _⟩⟩
    exact (e _ (pair_in g hx (pair_in g (d.nat n) (d.nat m))) k).symm.trans (hu n m)

end
end InvariantsUniversality.FixedMoving.Iteration
