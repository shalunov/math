import LengthRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (J G D E : GroupCode M) {Q R V F N W U σ τ θ ρ h d b e f g j t n l : M.obj}

/-- The scalar convention here uses only nonnegative parameters. -/
structure LinearCopy (R ρ σ n d h : M.obj) : Prop where
  embedding : Embedding J G h
  scalar : ∀ a x, M.mem a R → M.mem x J.carrier →
    M.app h (joinVal M ρ a x) = joinVal M σ a (M.app h x)
  length : ∀ x, M.mem x J.carrier → M.app d (M.app h x) = M.app n x

theorem injective_by_length (v : Hom J E h) (c : CutNorm E Q R f e)
    (s : Definite J Q n) (z : ∀ x, M.mem x J.carrier → M.app e (M.app h x) = M.app n x) :
    M.InjOn h J.carrier := by
  intro x y hx hy p
  have ix := inverse_mem J hx
  have eq : M.app h (difference J x y) = E.id := by
    unfold difference
    have w : J.prod (J.inverse x) x = J.id := (J.inv_law _ hx).1
    rw [v.2.2 _ _ ix hy,← p,← v.2.2 _ _ ix hx,w,v.2.1]
  have k : difference J x y = J.id := s _ (delta_mem J hx hy)
    ((z _ (delta_mem J hx hy)).symm.trans ((congrArg (M.app e) eq).trans c.zero))
  have a : J.prod x (J.inverse x) = J.id := (J.inv_law _ hx).2
  have r := congrArg (J.prod x) k
  unfold difference at r
  rw [← assoc J hx ix hy,a,(show J.prod J.id y = y from (J.unit_law _ hy).1),
    (show J.prod x J.id = x from (J.unit_law _ hx).2)] at r
  exact r.symm

theorem copy_through (a : CutNorm G Q R f d) (p : PowerAlgebra G D W)
    (u : MaxFIP M W U) (v : LimitGraph M R W U D.carrier d b)
    (c : CutNorm D Q R f b) (k : NormDistance D b t) (s : Separation D E t j)
    (r : CutNorm E Q R f e) (q : ∀ x, M.mem x D.carrier → M.app e (M.app j x) = M.app b x)
    (scale : Action D R τ) (act : PushAction D E R τ θ j)
    (defi : Definite J Q n) (src : Action J R ρ) (copy : LinearCopy J G R ρ σ n d h)
    (w : LengthRow G D R σ τ d U J.carrier h l) :
    ∃ i, LinearCopy J E R ρ θ n e i := by
  obtain ⟨i,m,o⟩ := post w.map s.reps.map
  have lj {x} (hx : M.mem x J.carrier) := (w.map.2 _ hx).1
  have same := fun {x y} (hx : M.mem x D.carrier) (hy : M.mem y D.carrier) =>
    almost_equal G D E p u a v c k s hx hy
  have emb := copy.embedding.1
  have hom : Hom J E i := by
    refine ⟨m,?_,?_⟩
    · rw [o _ J.unit_mem,← s.hom.2.1]
      exact same (lj J.unit_mem) D.unit_mem (w.unit _ J.unit_mem emb.2.1)
    · intro x y hx hy
      have xy := product_mem J hx hy
      rw [o _ xy,o _ hx,o _ hy,← s.hom.2.2 _ _ (lj hx) (lj hy)]
      exact (same (product_mem D (lj hx) (lj hy)) (lj xy)
        (w.product _ _ _ hx hy xy (emb.2.2 _ _ hx hy).symm)).symm
  have len (x) (hx : M.mem x J.carrier) : M.app e (M.app i x) = M.app n x := by
    rw [o _ hx,q _ (lj hx),← copy.length _ hx]
    exact v.exact_value a.add.1 a.line u (lj hx)
      (a.norm.2 _ (emb.1.2 _ hx).1).1 (w.length _ hx)
  refine ⟨i,⟨hom,injective_by_length J E hom r defi len⟩,?_,len⟩
  intro t x ht hx
  have ty := src.mem J ht hx
  rw [o _ ty,o _ hx,act.2 _ _ ht (lj hx)]
  exact (same (scale.mem D ht (lj hx)) (lj ty)
    (w.scalar _ _ _ ht hx ty (copy.scalar _ _ ht hx).symm)).symm

end IU1796.History
