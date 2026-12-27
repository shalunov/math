import IU13BLClosed

/-! Coordinatewise interpretation along the original graph of evaluated
names. This includes assignments of nonstandard finite arity. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU13B1.SmallNames Emb.Eval
variable {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
    {G : Set M.obj} (g : Generic P G)
    {Q : IU11121.Forcing.Order M.toSets} (L : Presentation Q)
    {Z : Set M.obj} (z : Generic Q Z)
    {T Y K F V D' : (extension L z).obj}
    {θ H J r k : M.obj}
variable {F' Y' U' Z' J' : (extension L z).obj}

def OnValues {M E : ZFCModel.{0}} (e : Inclusion M E) (T : E.obj) (W J : M.obj) (J' : E.obj) :=
  ∀ x, M.mem x W → ∀ y, Value E T (e.j x) y →
    Value E T (e.j (M.app J x)) (E.app J' y)

theorem on_values (tx : M.isTrans X) (tn : M.isTrans N) (a : Elementary M X N J)
    (pair : Paired L z T X N J U' Z' J') (m : (extension L z).Map J' U' Z') :
    OnValues (base L z) T X J J' := by
  let e := base L z
  intro x mx y v
  have f := (e.mem _ _).mpr (a.1.2 _ mx).1
  have t := trans_image e tn
  obtain ⟨u,w⟩ := total t T f
  have k := (pair.2.2.2.2.2.2 _ _).mpr ⟨x,mx,
    (val_iff (trans_image e tx) ((e.mem _ _).mpr mx)).mpr v,(val_iff t f).mpr w⟩
  have eq := map_at m k
  exact eq.symm ▸ w

theorem read_pair {E : ZFCModel.{0}} {e : Inclusion M E} {T t t' J' : E.obj}
    (tx : M.isTrans X) (tn : M.isTrans N) (a : Elementary M X N J)
    (mn : M.mem n X) (fn' : M.app J n = n) (fi : ∀ i, M.mem i n → M.app J i = i)
    (mw : M.mem W X) (mu : M.mem U X) (tu : Tuples M n W U)
    (ov : OnValues e T W J J')
    (ms : M.mem s U) (r : ReadsAs e T n s t)
    (q : ∀ i, E.mem i (e.j n) → E.app t' i = E.app J' (E.app t i)) :
    ReadsAs e T n (M.app J s) t' := by
  have u := transfer_tuples a tx tn mn mw mu tu
  rw [fn'] at u
  have m := u.1 _ ((a.mem_iff (tx _ mu _ ms) mu).mpr ms)
  intro i hi
  have p := (tu.1 _ ms).2 _ hi
  have k := a.atPair tx tn (tx _ mu _ ms) p.2
  rw [fi i hi] at k
  rw [map_at m k,q _ ((e.mem _ _).mpr hi)]
  exact ov _ p.1 _ (r _ hi)

theorem edge_iff (tx : M.isTrans X) (tn : M.isTrans N) (a : Elementary M X N J)
    (ma : M.mem A X) (mp : M.mem p X) (ms : M.mem s X) :
    M.atPair A p s ↔ M.atPair (M.app J A) (M.app J p) (M.app J s) :=
  (Emb.link_iff tx ma mp ms).symm.trans
    ((a.transfer3 (Emb.BisimTest.edge_test M 0 1 2 (by decide) (by decide) (by decide))
      ma mp ms).trans (Emb.link_iff tn (a.1.2 _ ma).1 (a.1.2 _ mp).1 (a.1.2 _ ms).1))

end IU13B1.Large.Lift
