import QuotientScalars1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G D E : GroupCode M) {Q R V F N W U σ τ θ A h d b e f g j t : M.obj}

theorem almost_equal (p : PowerAlgebra G D W) (u : MaxFIP M W U)
    (a : CutNorm G Q R f d) (v : LimitGraph M R W U D.carrier d b)
    (c : CutNorm D Q R f b) (k : NormDistance D b t) (s : Separation D E t j)
    {x y : M.obj} (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (l : Large M U (fun i => M.app x i = M.app y i)) :
    M.app j x = M.app j y := by
  apply (s.reps.equal _ _ hx hy).mpr
  apply (k.near D c hx hy).mpr
  obtain ⟨B,o,q⟩ := l
  refine v.exact_value a.add.1 a.line u (delta_mem D hx hy)
    ((a.line _).mpr (zero_cut a.add.1)) ⟨B,o,?_⟩
  intro Y i
  have m := u.sub o _ i
  have r := ((p.map _ hy).2 _ m).1
  have z : G.prod (G.inverse (M.app y Y)) (M.app y Y) = G.id := (G.inv_law _ r).1
  rw [p.delta G D hx hy m,q _ i]
  unfold difference
  rw [z,a.zero]

structure LengthRow (R σ τ d U A h l : M.obj) : Prop where
  map : M.Map l A D.carrier
  unit : ∀ x, M.mem x A → M.app h x = G.id → Large M U (fun Y =>
    M.app (M.app l x) Y = M.app D.id Y)
  product : ∀ x y z, M.mem x A → M.mem y A → M.mem z A →
    G.prod (M.app h x) (M.app h y) = M.app h z →
    Large M U (fun Y => M.app (D.prod (M.app l x) (M.app l y)) Y = M.app (M.app l z) Y)
  length : ∀ x, M.mem x A → Large M U (fun Y =>
    M.app d (M.app (M.app l x) Y) = M.app d (M.app h x))
  scalar : ∀ a x y, M.mem a R → M.mem x A → M.mem y A →
    joinVal M σ a (M.app h x) = M.app h y → Large M U (fun Y =>
      M.app (joinVal M τ a (M.app l x)) Y = M.app (M.app l y) Y)

theorem length_row (w : LengthWitness G R d σ V F N W U) (p : PowerAlgebra G D W)
    (n : M.Map d G.carrier R) (s : PointScalars D R σ τ W) (a : Axes M W N D.carrier)
    (size : M.AtMost A M.K) (m : M.Map h A G.carrier) :
    ∃ l, LengthRow G D R σ τ d U A h l := by
  obtain ⟨j,r,mj,mr,key⟩ := index_row size m G.unit_mem
  obtain ⟨f,o⟩ := w.witness.alphabet.name mr
  obtain ⟨_,g'⟩ := w.reduct G
  have tr := g'.row G mr o
  obtain ⟨i,mi,k⟩ := axis_map G D p w.witness a
  obtain ⟨v,mv,q⟩ := post mj o.1
  obtain ⟨l,ml,t'⟩ := post mv mi
  have eq (x) (hx : M.mem x A) (Y) (hy : M.mem Y W) :
      M.app (M.app l x) Y = M.app Y (M.app f (M.app j x)) := by
    rw [t' _ hx,k _ (mv.2 _ hx).1 _ hy,q _ hx]
  have u := w.witness.ultra
  refine ⟨l,ml,?_,?_,?_,?_⟩
  · intro x hx e
    obtain ⟨B,c,k'⟩ := (tr.unit _ (mj.2 _ hx).1).mp ((key _ hx).trans e)
    refine ⟨B,c,fun Y l' => ?_⟩
    dsimp only
    rw [eq _ hx _ (u.sub c _ l'),p.unit _ (u.sub c _ l')]
    exact k' _ l'
  · intro x y z hx hy hz e
    have b' := tr.mul _ _ _ (mj.2 _ hx).1 (mj.2 _ hy).1 (mj.2 _ hz).1
    rw [key _ hx,key _ hy,key _ hz] at b'
    obtain ⟨B,c,k'⟩ := b'.mp e
    refine ⟨B,c,fun Y l' => ?_⟩
    have v' := u.sub c _ l'
    dsimp only
    rw [p.mul _ _ (ml.2 _ hx).1 (ml.2 _ hy).1 _ v',eq _ hx _ v',eq _ hy _ v',eq _ hz _ v']
    exact k' _ l'
  · intro x hx
    obtain ⟨B,t,k'⟩ := w.fixed G n mr o (mj.2 _ hx).1
    refine ⟨B,t,fun Y l' => ?_⟩
    dsimp only
    rw [eq _ hx _ (u.sub t _ l'),← key _ hx]
    exact k' _ l'
  · intro a x y ha hx hy e
    have b' := w.witness.test mr o (mj.2 _ hx).1 (mj.2 _ hy).1 (mj.2 _ hy).1
      (P := fun x y _ => joinVal M σ a x = y) (w.atoms.action _ ha)
    rw [key _ hx,key _ hy] at b'
    obtain ⟨B,c,k'⟩ := b'.mp e
    refine ⟨B,c,fun Y l' => ?_⟩
    have v' := u.sub c _ l'
    dsimp only
    rw [s.2 _ _ ha (ml.2 _ hx).1 _ v',eq _ hx _ v',eq _ hy _ v']
    exact k' _ l'

end IU1796.History
