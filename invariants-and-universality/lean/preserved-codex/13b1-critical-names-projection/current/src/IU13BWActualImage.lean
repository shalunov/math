import IU13BWSaturated
import IU13BWCoverImage

/-! Read the actual image of the source predicate using the same
atomic lift, even at old names outside the image of the ground map. -/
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

include w in
theorem predicate_pair (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (n : M.isTrans N) (e : Elementary M (M.app H θ) N j)
    (md : M.mem C.carrier (M.app H θ)) (mr : M.mem C.edges (M.app H θ))
    (fr : M.app j C.edges = C.edges)
    (fix : ∀ p, Q.valid p → M.app j p = p) (tf : Same A g W T)
    {J L₁ L₂ : (extension A g).obj} (v : Paired A g T (M.app H θ) N j L₁ L₂ J)
    (mx : M.mem X (M.app H θ)) (mb : M.mem B (M.app H θ))
    (tx : M.isTrans X) (s : Stable C X B)
    (vy : Value (extension A g) T (check A g B) Y) :
    let E := extension A g
    E.mem Y L₁ ∧ ∀ x, M.mem x (M.app j X) → ∀ z, Value E T (check A g x) z →
      (E.mem z (E.app J Y) ↔ Read A g T (M.app j B) x) := by
  let i := base A g
  have t := h.trans o (at_top _ _)
  have m := paired_embedding A g C w o lim h n e md mr fr fix tf v
  have a := (v.2.2.1 Y).mpr ⟨_,(i.mem _ _).mpr mb,vy⟩
  obtain ⟨Z,u⟩ := total (trans_image i n) T ((i.mem _ _).mpr (e.1.2 _ mb).1)
  have edge := (v.2.2.2.2.2.2 Y Z).mpr ⟨B,mb,(val_iff (trans_image i t)
    ((i.mem _ _).mpr mb)).mpr vy,(val_iff (trans_image i n)
      ((i.mem _ _).mpr (e.1.2 _ mb).1)).mpr u⟩
  obtain ⟨S,r,b'⟩ := complete_rows C tx
  have ms := triples_mem o lim h md mx b'
  have sat := e.saturated t n mr ms mb (s.2 S r b')
  rw [fr] at sat
  have read := e.completeRows t n C mr fr mx ms r
  intro E
  refine ⟨a,fun x hx z vz => ?_⟩
  have eq : E.app J Y = Z := map_at m.1 edge
  rw [eq]
  exact sat_read A g C w tf (e.map_trans n mx tx) read sat
    (e.keys t n mb mx (s.keys C)) hx vz u

end IU13B1.SmallNames
