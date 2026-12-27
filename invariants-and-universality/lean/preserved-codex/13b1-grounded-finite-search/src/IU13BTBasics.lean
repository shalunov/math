import IU13BWitnessBridge

/-! Finite lists with von Neumann indices in the original ground. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}

theorem inside {i j : ℕ} : digit i ∈ digit j ↔ i < j := by
  rw [← width_eq j,width_iff]

theorem match_digits (i : ℕ) (x y : C) :
    Match (digit i) (tape x) (tape y) ↔ Same i x y := by
  rw [← width_eq,match_iff]

theorem omega_down (n : ℕ) : digit n ⊆ omegaSet := by
  intro z m
  obtain ⟨i,_,rfl⟩ := (digit_mem _ _).mp m
  exact mem_omegaSet _

def tab (n : ℕ) (u : Fin n → Z) : Z := range fun j => pair (digit j.val) (u j)

theorem tab_entry {n : ℕ} {u : Fin n → Z} {i z : Z} :
    pair i z ∈ tab n u ↔ ∃ j : Fin n, i = digit j.val ∧ z = u j := by
  constructor
  · intro h
    obtain ⟨j,e⟩ := mem_range.mp h
    obtain ⟨l,r⟩ := pair_inj.mp e
    exact ⟨_,l.symm,r.symm⟩
  · rintro ⟨j,rfl,rfl⟩
    exact mem_range.mpr ⟨j,rfl⟩

theorem tab_at {n : ℕ} (u : Fin n → Z) (j : Fin n) (z : Z) :
    pair (digit j.val) z ∈ tab n u ↔ z = u j := by
  rw [tab_entry]
  constructor
  · rintro ⟨i,e,t⟩
    obtain rfl : j = i := Fin.ext (digit_inj e)
    exact t
  · exact fun e => ⟨_,rfl,e⟩

theorem tab_mem (s : Ground) {n : ℕ} {u : Fin n → Z} (m : ∀ i, u i ∈ s.M) :
    tab n u ∈ s.M :=
  finite_range s _ fun i => (s.B.checkFragment s.P).pair (s.nat _) (m i)

theorem tab_bound {n : ℕ} {u : Fin n → Z} {X : Z} (m : ∀ i, u i ∈ X) :
    tab n u ⊆ prod omegaSet X ∧ Finite ↥(tab n u) := by
  constructor
  · intro z hz
    obtain ⟨i,rfl⟩ := mem_range.mp hz
    exact pair_mem_prod.mpr ⟨mem_omegaSet _,m i⟩
  · let f : Fin n → ↥(tab n u) := fun i => ⟨_,mem_range.mpr ⟨i,rfl⟩⟩
    apply Finite.of_surjective f
    rintro ⟨z,h⟩
    obtain ⟨i,rfl⟩ := mem_range.mp h
    exact ⟨i,rfl⟩

def Vector (X n u : Z) :=
  (∀ z ∈ u, ∃ i ∈ n, ∃ x ∈ X, z = pair i x) ∧
  ∀ i ∈ n, ∃ x ∈ X, pair i x ∈ u ∧ ∀ y ∈ X, pair i y ∈ u → y = x

theorem vector_iff {n : ℕ} {X u : Z} :
    Vector X (digit n) u ↔ ∃ f : Fin n → Z, (∀ j, f j ∈ X) ∧ u = tab n f := by
  constructor
  · rintro ⟨l,h⟩
    choose f m e w using fun j : Fin n => h _ (inside.mpr j.isLt)
    refine ⟨_,m,ZFSet.ext fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨i,hi,x,hx,rfl⟩ := l _ hz
      obtain ⟨j,k,rfl⟩ := (digit_mem _ _).mp hi
      exact (tab_at f ⟨j,k⟩ x).mpr (w _ x hx hz)
    · intro hz
      obtain ⟨j,rfl⟩ := mem_range.mp hz
      exact e j
  · rintro ⟨f,m,rfl⟩
    constructor
    · intro z hz
      obtain ⟨j,rfl⟩ := mem_range.mp hz
      exact ⟨_,inside.mpr j.isLt,_,m j,rfl⟩
    · intro i hi
      obtain ⟨j,k,rfl⟩ := (digit_mem _ _).mp hi
      exact ⟨_,m ⟨j,k⟩,(tab_at f ⟨j,k⟩ _).mpr rfl,fun y _ => (tab_at f ⟨j,k⟩ y).mp⟩

namespace Expr
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A

def vector (X n u : Tm) : Fm :=
  both (Ab u fun z => Eb n fun i => Eb X fun x => equal z (op i x))
    (Ab n fun i => Eb X fun x =>
      both (member (op i x) u) (Ab X fun y => implies (member (op i y) u) (equal y x)))

def sub (x y : Tm) : Fm := Ab x fun i => member i y

end Expr

def Sub (x y : Z) := ∀ i ∈ x, i ∈ y

theorem sub_iff {x y : Z} : Sub x y ↔ x ⊆ y :=
  ⟨fun h _ => h _,fun h _ k => h k⟩

end IU13B.Search
