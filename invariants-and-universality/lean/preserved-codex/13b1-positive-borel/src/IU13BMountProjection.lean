import IU13BMountListsCopy
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T R P G d a b i j g S B C U : M.obj}

/-- Bounded projection drops the last coordinate, bounded by the first.
The two-coordinate table supports exchange of the remaining coordinates. -/
def BPr (M : ZFCModel.{0}) (κ S U : M.obj) :=
  ∀ i j, M.mem i κ → M.mem j κ →
    (M.atPair S i j ↔ ∃ k, M.mem k i ∧ M.atPair U (M.ordered i j) k)

structure OrderProjection (M : ZFCModel.{0}) (κ Λ F H : M.obj) : Prop where
  small : M.isTrans κ
  big : M.isTrans Λ
  order : ∀ S C, M.atPair F S C →
    (∀ i j, M.mem i κ → M.mem j κ → (M.atPair S i j ↔ M.mem i j)) →
    ∀ i j, M.mem i Λ → M.mem j Λ → (M.atPair C i j ↔ M.mem i j)
  exchange : ∀ S C, M.atPair F S C → ∃ T D, M.atPair F T D ∧
    (∀ i j, M.mem i κ → M.mem j κ → (M.atPair T i j ↔ M.atPair S j i)) ∧
    ∀ i j, M.mem i Λ → M.mem j Λ → (M.atPair D i j ↔ M.atPair C j i)
  projection : ∀ S C U V, M.atPair F S C → M.atPair H U V →
    BPr M κ S U → BPr M Λ C V

theorem OrderProjection.binary (o : OrderProjection M κ Λ F H) (c : Cube M κ Λ E F H)
    (s : M.atPair F S C) (r : M.atPair F U B)
    (eq : ∀ i j, M.mem i κ → M.mem j κ → (M.atPair S i j ↔ ∃ k, M.mem k j ∧ M.atPair U i k))
    (al : M.mem a Λ) (bl : M.mem b Λ) (ab : M.atPair C a b) :
    ∃ k, M.mem k b ∧ M.atPair B a k := by
  obtain ⟨Y,Z,y,l,h⟩ := o.exchange _ _ s
  obtain ⟨W,J,w,u,v⟩ := c.binary _ _ r 1 2
  have m := o.projection _ _ _ _ y w (by
    intro i j ik jk
    rw [l _ _ ik jk,eq _ _ jk ik]
    exact exists_congr fun k => and_congr_right fun ki =>
      (u _ (triple_in ik jk (o.small _ ik _ ki))).symm)
  obtain ⟨k,kb,t⟩ := (m _ _ bl al).mp ((h _ _ bl al).mpr ab)
  exact ⟨_,kb,(v _ (triple_in bl al (o.big _ bl _ kb))).mp t⟩

theorem row_test {z : Bool} (r : ShortBinaryTest M g d S z) :
    M.atPair S i j ↔ ∃ x y, M.atPair g i x ∧ M.atPair d j y ∧ testAt M z x y := by
  change M.mem (M.ordered i j) S ↔ _
  rw [r]
  constructor
  · rintro ⟨_,_,_,_,x,y,e,k⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨_,_,x,y,k⟩
  rintro ⟨x,y,l,h,v⟩
  exact ⟨_,_,_,_,l,h,rfl,v⟩
end IU13B1.Neeman
