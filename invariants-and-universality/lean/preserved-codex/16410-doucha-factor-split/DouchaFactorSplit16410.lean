import DouchaMixedCut16410

/-! Replace one witnessed mixed edge by two same-factor edges. Both
ambient products and the original two radius budgets are preserved.
No reduction of an arbitrary factorization is asserted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

/-- The two genuine inclusion paths agree on actual base elements.
This does not say that any two group elements commute. -/
def CommonImage (C : GroupCode M) (f g p v : M.obj) : Prop :=
  ∀ c, M.mem c C.carrier → M.app p (M.app f c) = M.app v (M.app g c)

def TwoRows (C L R U : GroupCode M) (f g p v d e x y : M.obj) (q : Radius M) : Prop :=
  ∃ c z, M.mem c C.carrier ∧ M.mem (M.app f c) L.carrier ∧ M.mem z R.carrier ∧
    z = R.prod (R.inverse (M.app g c)) y ∧
    (∃ a b u : Radius M, a.sum b u ∧ u.le q ∧
      a.small d x (M.app f c) ∧ b.small e R.id z) ∧
    U.prod (M.app p x) (M.app v R.id) = M.app p x ∧
    U.prod (M.app p (M.app f c)) (M.app v z) = M.app v y

/-- A single mixed pair (x,y) is replaced by the two within-factor
pairs (x,f(c)) and (1,g(c)⁻¹*y), preserving the column products. -/
theorem mixed_witness_two_rows {C L R U : GroupCode M} {f g p v d e x y : M.obj}
    (jL : Embedding C L f) (jR : Embedding C R g)
    (iL : Embedding L U p) (iR : Embedding R U v)
    (square : CommonImage C f g p v) (D : MetricCuts R e)
    (hx : M.mem x L.carrier) (hy : M.mem y R.carrier)
    (q : Radius M) (w : Witness M C.carrier d e f g x y q) :
    TwoRows C L R U f g p v d e x y q := by
  obtain ⟨c,hc,a,b,u,sum,le,left,body⟩ := w
  let t := M.app g c
  let z := R.prod (R.inverse t) y
  have ht : M.mem t R.carrier := (jR.1.1.2 _ hc).1
  have hz : M.mem z R.carrier := product_mem R (inverse_mem R ht) hy
  have idLeft : R.prod (R.inverse t) t = R.id := (R.inv_law _ ht).1
  have shifted : b.small e (R.prod (R.inverse t) t) z :=
    (D.left _ _ _ (inverse_mem R ht) ht hy b).mp body
  have right : b.small e R.id z := idLeft ▸ shifted
  have untwist : R.prod t z = y := by
    calc
      R.prod t z = R.prod (R.prod t (R.inverse t)) y :=
        (R.assoc t (R.inverse t) y ht (inverse_mem R ht) hy).symm
      _ = R.prod R.id y := congrArg (fun k => R.prod k y) (R.inv_law _ ht).2
      _ = y := (R.unit_law _ hy).1
  refine ⟨c,z,hc,(jL.1.1.2 _ hc).1,hz,rfl,⟨a,b,u,sum,le,left,right⟩,?_,?_⟩
  · rw [iR.1.2.1]
    exact (U.unit_law _ (iL.1.1.2 _ hx).1).2
  · calc
      U.prod (M.app p (M.app f c)) (M.app v z) = U.prod (M.app v t) (M.app v z) :=
        congrArg (fun s => U.prod s (M.app v z)) (square c hc)
      _ = M.app v (R.prod t z) := (iR.1.2.2 _ _ ht hz).symm
      _ = M.app v y := congrArg (M.app v) untwist

/-- The actual internal mixed-cut graph carries a same-factor split
at every qualifying mixed pair, on the same ambient inclusion diagram. -/
theorem split_mixed_cut_graph {C L R U : GroupCode M} {f g p v d e : M.obj}
    (jL : Embedding C L f) (jR : Embedding C R g)
    (iL : Embedding L U p) (iR : Embedding R U v)
    (square : CommonImage C f g p v)
    (DL : MetricCuts L d) (DR : MetricCuts R e) (same : Agrees M C.carrier d e f g) :
    ∃ B,
      (∀ x y, M.mem x L.carrier → M.mem y R.carrier → ∀ q : Radius M,
        q.small B x y ↔ Witness M C.carrier d e f g x y q) ∧
      ∀ x y, M.mem x L.carrier → M.mem y R.carrier → ∀ q : Radius M,
        q.small B x y → TwoRows C L R U f g p v d e x y q := by
  obtain ⟨B,read,_,_⟩ := checked_mixed_restrictions DL DR jL jR same
  exact ⟨B,read,fun x y hx hy q h =>
    mixed_witness_two_rows jL jR iL iR square DR hx hy q ((read x y hx hy q).mp h)⟩

end IU16410.DouchaMixed
