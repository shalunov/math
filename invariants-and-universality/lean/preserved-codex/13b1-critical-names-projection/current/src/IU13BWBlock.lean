import IU13BWFull
import IU13BEmbComplete

/-! Control both coordinates of an atomic test and its entire truth table
inside the domain of the very same elementary embedding. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

variable {Q : IU11121.Forcing.Order M.toSets} (C : Presentation Q) {W : Set M.obj} (w : Generic Q W)
variable {X x y p : M.obj}

theorem rank_pair (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (mx : M.mem x (M.app H θ)) (my : M.mem y (M.app H θ)) :
    M.mem (M.ordered x y) (M.app H θ) := by
  obtain ⟨a,m,u,v⟩ := common_bound o h mx my
  have l := lim _ m
  have l' := lim _ l
  have l'' := lim _ l'
  exact h.mono o (at_top _ _) l'' _ (Emb.ordered_at h (below_top l') (below_top l'')
    (at_top _ _) (at_top _ _) ((h.2 _ (below_top l) _).mpr ⟨_,at_top _ _,u⟩)
    ((h.2 _ (below_top l) _).mpr ⟨_,at_top _ _,v⟩))

theorem table (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (md : M.mem C.carrier (M.app H θ))
    (mx : M.mem x (M.app H θ)) (my : M.mem y (M.app H θ)) :
    ∃ X S, M.mem X (M.app H θ) ∧ M.mem S (M.app H θ) ∧ M.isTrans X ∧
      M.mem x X ∧ M.mem y X ∧ CompleteRows C X S := by
  obtain ⟨a,m,u,v⟩ := common_bound o h mx my
  have l := lim _ m
  have t := h.trans o (below_top l)
  have k := Emb.level_mem h (at_top _ _) l
  obtain ⟨S,r,b'⟩ := complete_rows C t
  exact ⟨_,_,k,triples_mem o lim h md k b',t,
    (h.2 _ (below_top l) _).mpr ⟨_,at_top _ _,u⟩,
    (h.2 _ (below_top l) _).mpr ⟨_,at_top _ _,v⟩,r⟩

end IU13B1.SmallNames
