import IU13BWBlock
import IU13BEmbChild

/-! Reflect both atomic forcing relations through the same ground j,
including witnesses on the target side not in the image of j. -/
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

theorem hasChild_iff {S : M.obj} (tx : M.isTrans X) (r : CompleteRows C X S)
    (v : Q.valid p) (mx : M.mem x X) (my : M.mem y X) :
    HasChild M C.edges S p x y ↔ Belongs M C.edges p x y :=
  exists_congr fun _ => and_congr_right fun hz => r.bisim tx v mx
    (Emb.BisimTest.name_mem tx my hz)

theorem atomic (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (n : M.isTrans N) (e : Elementary M (M.app H θ) N j)
    (md : M.mem C.carrier (M.app H θ)) (mr : M.mem C.edges (M.app H θ))
    (fr : M.app j C.edges = C.edges)
    (v : Q.valid p) (fp : M.app j p = p)
    (mx : M.mem x (M.app H θ)) (my : M.mem y (M.app H θ)) :
    (Bisim M C.edges p (M.app j x) (M.app j y) ↔ Bisim M C.edges p x y) ∧
    (Belongs M C.edges p (M.app j x) (M.app j y) ↔ Belongs M C.edges p x y) := by
  obtain ⟨X,S,k,m,t,a,b',r⟩ := table C o lim h md mx my
  have z := h.trans o (at_top _ _)
  have q := e.completeRows z n C mr fr k m r
  have t' := e.transitive z n k t
  have a' := (e.mem_iff mx k).mpr a
  have b'' := (e.mem_iff my k).mpr b'
  have mp := z _ md _ ((C.valid _).mpr v)
  have l := rank_pair o lim h mx my
  have u := e.row_iff z n m mp mx my l
  have w' := e.child_iff z n mr m mp mx my l (rank_pair o lim h mp l)
  rw [fp] at u
  rw [fr,fp] at w'
  exact ⟨(q.bisim t' v a' b'').symm.trans (u.trans (r.bisim t v a b')),
    (hasChild_iff C t' q v a' b'').symm.trans (w'.trans (hasChild_iff C t r v a b'))⟩

end IU13B1.SmallNames
