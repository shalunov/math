import FixedLanguage
/-! Current internal maximality by inclusion is equivalent to coverage.
This uses the adjoin operation of the very model being tested. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

def MaxByInclusion (A : Stock V) (E D : V.obj) :=
  InternalAnti A E D ∧ ∀ B, InternalAnti A E B → V.sub D B → B = D

theorem maximal_iff {A : Stock V} {E D : V.obj}
    (refl : ∀ x, V.mem x A.Q → V.atPair E x x) :
    Maximal A E D ↔ MaxByInclusion A E D := by
  constructor
  · rintro ⟨a,m⟩
    refine ⟨a,?_⟩
    intro B b s
    apply V.laws.ext
    intro x
    refine ⟨?_,s _⟩
    intro hx
    obtain ⟨y,hy,c⟩ := m _ (b.1 x hx)
    exact (b.2 _ _ hx (s _ hy) c).symm ▸ hy
  · rintro ⟨a,m⟩
    refine ⟨a,?_⟩
    intro x hx
    by_contra miss
    have b : InternalAnti A E (V.adjoin D x) := by
      constructor
      · intro t ht
        rcases (V.adjoin_iff _ _ _).mp ht with h | rfl
        · exact a.1 _ h
        · exact hx
      intro u v hu hv c
      rcases (V.adjoin_iff _ _ _).mp hu with h | rfl <;>
        rcases (V.adjoin_iff _ _ _).mp hv with k | rfl
      · exact a.2 _ _ h k c
      · obtain ⟨r,hr,e,f⟩ := c
        exact (miss ⟨_,h,_,hr,f,e⟩).elim
      · exact (miss ⟨_,k,c⟩).elim
      · rfl
    have eq := m _ b (fun _ t => (V.adjoin_iff _ _ _).mpr (.inl t))
    have u : V.mem x D := eq ▸ (show V.mem x (V.adjoin D x) from
      (V.adjoin_iff _ _ _).mpr (.inr rfl))
    exact miss ⟨x,u,x,hx,refl x hx,refl x hx⟩

variable {G : Set V.obj} {N : V.obj}

theorem successor_maximal (A : Stock V) (h : EdgeName A N) (g : Generic (first V) G)
    (D : (Ext g).obj) :
    Maximal (refresh A g) (g.name N) D ↔ MaxByInclusion (refresh A g) (g.name N) D :=
  maximal_iff (fun _ hx => (edge_valuation A h g _ _).mpr (IU11121.Forcing.self hx))

theorem successor_common (A : Stock V) (h : EdgeName A N) (g : Generic (first V) G)
    (x y : (Ext g).obj) :
    common (Ext g) (refresh A g).Q (g.name N) x y ↔
      ∃ z : (Ext g).obj, Refines (successor A g) z x ∧ Refines (successor A g) z y := by
  constructor
  · rintro ⟨z,_,u,v⟩
    exact ⟨z,(edge_valuation A h g _ _).mp u,(edge_valuation A h g _ _).mp v⟩
  · rintro ⟨z,u,v⟩
    exact ⟨z,u.1,(edge_valuation A h g _ _).mpr u,(edge_valuation A h g _ _).mpr v⟩

end IU13B2.Dyadic.FixLabels
