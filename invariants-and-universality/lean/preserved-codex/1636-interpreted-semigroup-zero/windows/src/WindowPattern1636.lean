import IU1636Upper

/-! Interpret the actual tagged open ladder intervals of the locked
block. The points of a diagram and its host addresses are ordinals
below Λ. The three relations are arbitrary sets in the interpretation. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

abbrev OpenIndex (L : Hosts.Ladder) :=
  {r : Hosts.V × Hosts.N × Hosts.V // r.2.2 ∈ Hosts.inside L r.1 r.2.1}

def windowEntry (L : Hosts.Ladder) (r : OpenIndex L) : Name A :=
  pair (pair (tag r.val.2.1) (tag r.val.2.2)) (tag (Hosts.tag L r.val.1))

def windows (L : Hosts.Ladder) : Name A := listName (windowEntry L)

theorem in_window (U : Ultra A) (L : Hosts.Ladder) (i : Hosts.V) (ξ : Hosts.N)
    (j : Hosts.V) (h : j ∈ Hosts.inside L i ξ) :
    Entry (obj U (windows L)) (obj U (tag ξ)) (obj U (tag j))
      (obj U (tag (Hosts.tag L i))) := by
  rw [Entry,Edge,opair_at,opair_at]
  exact list_in (windowEntry L) ⟨(i,ξ,j),h⟩ U

def Link {V : Ultra A} (H t x y : Obj V) := Edge H t (opair x y)
def Test3 {V : Ultra A} (H t x y z : Obj V) := Edge H t (opair x (opair y z))

def Exclusion {V : Ultra A} (B C D : Obj V) :=
  ∀ t ∈ card V lam, ∀ x y z w, Link B t x y → Link C t y z → Link C t y w →
    ¬ Test3 D t x z w

def LineAt {V : Ultra A} (B C P S t a : Obj V) :=
  ∀ ξ i k, Entry P ξ i k → ∀ x w, Edge a i x → Edge a k w →
    (ξ ∉ S → Link B t x w) ∧ (ξ ∈ S → Link C t x w)

def TripleAt {V : Ultra A} (D P S t a : Obj V) :=
  ∀ ξ i j k, Entry P ξ i k → Entry P ξ j k → i ∈ j → ξ ∉ S →
    ∀ x z w, Edge a i x → Edge a j z → Edge a k w → Test3 D t x z w

def PatternAt {V : Ultra A} (B C D P S t a : Obj V) :=
  Arr a (card V lam) (card V lam) ∧ LineAt B C P S t a ∧ TripleAt D P S t a

def AllPatterns {V : Ultra A} (B C D P : Obj V) :=
  ∀ S ∈ power (card V nu), ∃ t ∈ card V lam, ∃ a, PatternAt B C D P S t a

def MissingPattern {V : Ultra A} (P : Obj V) :=
  ∀ B C D, Exclusion B C D → ¬ AllPatterns B C D P
end IU.Model1636.Extension
