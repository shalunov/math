import LimitTests1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D : GroupCode M) {d x y z a b : M.obj}

def Near (M : ZFCModel.{0}) (d x y : M.obj) := ∀ q : Radius M, q.small d x y

theorem Near.refl (g : PreGauge D d) (hx : M.mem x D.carrier) : Near M d x x :=
  g.diag x hx

theorem Near.symm (g : PreGauge D d) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (p : Near M d x y) : Near M d y x := fun q => g.symm _ _ hx hy q (p q)

theorem Near.trans (g : PreGauge D d) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (hz : M.mem z D.carrier) (p : Near M d x y) (r : Near M d y z) : Near M d x z := by
  intro q
  obtain ⟨c,s,h,e⟩ := two_steps q
  exact g.upper _ _ hx hz _ _ e (g.triangle _ _ _ hx hy hz _ _ _ h (p c) (r c))

theorem Near.left (g : PreGauge D d) (ha : M.mem a D.carrier) (hx : M.mem x D.carrier)
    (hy : M.mem y D.carrier) (p : Near M d x y) : Near M d (D.prod a x) (D.prod a y) :=
  fun q => (g.left _ _ _ ha hx hy q).mp (p q)

theorem Near.right (g : PreGauge D d) (ha : M.mem a D.carrier) (hx : M.mem x D.carrier)
    (hy : M.mem y D.carrier) (p : Near M d x y) : Near M d (D.prod x a) (D.prod y a) := by
  have diff {x y} (u : M.mem x D.carrier) (v : M.mem y D.carrier) (q : Radius M) :
      q.small d x y ↔ q.small d D.id (difference D x y) := by
    have t := g.left _ _ _ (inverse_mem D u) u v q
    have e : D.prod (D.inverse x) x = D.id := (D.inv_law _ u).1
    rw [e] at t
    exact t
  intro q
  obtain ⟨r,h⟩ := g.control _ ha q
  apply (diff (product_mem D hx ha) (product_mem D hy ha) _).mpr
  rw [difference_right D ha hx hy]
  unfold conjugate
  rw [inverse_inverse D ha]
  exact h _ (product_mem D (inverse_mem D hx) hy) ((diff hx hy r).mp (p r))

theorem Near.mul (g : PreGauge D d) (ha : M.mem a D.carrier) (hb : M.mem b D.carrier)
    (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (p : Near M d a b) (q : Near M d x y) : Near M d (D.prod a x) (D.prod b y) :=
  Near.trans D g (product_mem D ha hx) (product_mem D hb hx) (product_mem D hb hy)
    (Near.right D g hx ha hb p) (Near.left D g hb hx hy q)

theorem Near.inv (g : PreGauge D d) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (p : Near M d x y) : Near M d (D.inverse x) (D.inverse y) := by
  have ix := inverse_mem D hx
  have iy := inverse_mem D hy
  have t := Near.right D g iy (product_mem D ix hx) (product_mem D ix hy) (Near.left D g ix hx hy p)
  have a : D.prod (D.inverse x) x = D.id := (D.inv_law _ hx).1
  have b : D.prod y (D.inverse y) = D.id := (D.inv_law _ hy).2
  have l : D.prod D.id (D.inverse y) = D.inverse y := (D.unit_law _ iy).1
  have r : D.prod (D.inverse x) D.id = D.inverse x := (D.unit_law _ ix).2
  rw [a,l,assoc D ix hy iy,b,r] at t
  exact Near.symm D g iy ix t

theorem near_graph (d : M.obj) : ∃ R, M.Rel D.carrier D.carrier R (Near M d) := by
  obtain ⟨Q,q,_⟩ := fractions M
  obtain ⟨R,r⟩ := M.relate D.carrier D.carrier (push Q (M.env d))
    (fun s => ∀ b, M.mem b (s 2) → Test M (s 3) (s 0) (s 1) b) (by unfold Test; sets16410)
  change M.Rel D.carrier D.carrier R (fun x y => ∀ b, M.mem b Q → Test M d x y b) at r
  refine ⟨R,r.1,fun x y hx hy => (r.2 _ _ hx hy).trans ⟨fun h a => test_iff.mp (h _ (q.has a)),?_⟩⟩
  intro h b hb
  obtain ⟨a,rfl⟩ := (q _).mp hb
  exact test_iff.mpr (h _)

end IU1796.History
