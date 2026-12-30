import IU13BMountRowsAcross
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Los
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}

def Array (M : ZFCModel.{0}) (Q κ n C : M.obj) :=
  M.Map C n Q ∧ ∀ j f, M.atPair C j f → M.Map f κ Q

def RowAt (M : ZFCModel.{0}) (C i t : M.obj) :=
  ∀ j f x, M.atPair C j f → M.atPair t j x → M.atPair f i x

def SeedAt (M : ZFCModel.{0}) (C G a s : M.obj) :=
  ∀ j f x, M.atPair C j f → M.atPair s j x → ∃ p, p = M.ordered f a ∧ M.atPair G p x

def TruthSlice (M : ZFCModel.{0}) (Q κ n C D S : M.obj) :=
  M.mem S Q ∧ M.sub S κ ∧ ∀ i, M.mem i κ → ∀ t, M.Map t n Q →
    RowAt M C i t → (M.mem i S ↔ M.mem t D)

def TruthLift (M : ZFCModel.{0}) (Q κ Λ E P G n D B : M.obj) :=
  ∀ C, Array M Q κ n C → ∃ S I, TruthSlice M Q κ n C D S ∧ M.atPair E S I ∧
    ∀ a, M.mem a Λ → ∀ s, M.Map s n P → SeedAt M C G a s →
      (M.mem a I ↔ M.mem s B)

theorem array : Array M Q κ n C ↔ Columns M Q κ n C := by
  refine ⟨fun h => ⟨h.1,fun _ i => h.2 _ _ (h.1.2 _ i).2⟩,fun h => ⟨h.family,?_⟩⟩
  intro j f u
  rw [←map_at h.family u]
  exact h.functions _ (pair_domain h.family u).1

theorem row (c : Columns M Q κ n C) (ik : M.mem i κ) (mt : M.Map t n Q) :
    RowAt M C i t ↔ ∀ j, M.mem j n → M.app t j = M.app (M.app C j) i := by
  constructor
  · intro a j jn
    exact (map_at (c.functions _ jn) (a _ _ _ (c.family.2 _ jn).2 (mt.2 _ jn).2)).symm
  intro e j f x jf jx
  have jn := (pair_domain mt jx).1
  rw [←map_at c.family jf,←map_at mt jx,e _ jn]
  exact ((c.functions _ jn).2 _ ik).2

theorem point (c : Columns M Q κ n C) (tq : M.isTrans Q)
    (cq : M.mem C Q) (ik : M.mem i κ) : ∃ t, M.Map t n Q ∧ RowAt M C i t := by
  obtain ⟨t,m,h⟩ := c.at_point ik tq cq
  exact ⟨_,m,(row c ik m).mpr h⟩

theorem seed (m : Plane M Q κ Λ E F H T R P G)
    (c : Columns M Q κ n C) (al : M.mem a Λ) (ms : M.Map s n P) :
    SeedAt M C G a s ↔ ReadsAt M n G C a s := by
  constructor
  · intro h j jn
    obtain ⟨_,rfl,u⟩ := h _ _ _ (c.family.2 _ jn).2 (ms.2 _ jn).2
    exact map_at m.map u
  intro h j f x jf jx
  have jn := (pair_domain ms jx).1
  rw [←map_at c.family jf,←map_at ms jx,←h _ jn]
  have u := m.total (c.family.2 _ jn).1 (c.functions _ jn) al
  exact ⟨_,rfl,(m.map.2 _ (u.stock m.terms)).2⟩
end Los
end IU13B1.Neeman
