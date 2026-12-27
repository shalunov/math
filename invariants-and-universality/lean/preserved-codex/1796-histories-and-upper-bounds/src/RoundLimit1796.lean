import RadiusArithmetic1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

def Rounded (M : ZFCModel.{0}) (d x y : M.obj) (q : Radius M) :=
  ∃ r, Strict r q ∧ r.small d x y

def Cap (M : ZFCModel.{0}) (d x y : M.obj) (c q : Radius M) :=
  ¬q.le c ∨ Rounded M d x y q

variable (D : GroupCode M) {d x y z a : M.obj} {q r s c : Radius M}

theorem Rounded.upper (v : Rounded M d x y q) (le : q.le r) : Rounded M d x y r := by
  obtain ⟨u,h,b⟩ := v
  exact ⟨u,⟨le_radius h.1 le,fun e => h.2 (le_radius le e)⟩,b⟩

theorem Rounded.symm (g : PreGauge D d) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (v : Rounded M d x y q) : Rounded M d y x q := by
  obtain ⟨u,h,b⟩ := v
  exact ⟨u,h,g.symm _ _ hx hy _ b⟩

theorem Rounded.change_right (g : PreGauge D d) (hx : M.mem x D.carrier)
    (hy : M.mem y D.carrier) (hz : M.mem z D.carrier)
    (v : Rounded M d x y q) (n : Near M d y z) : Rounded M d x z q := by
  obtain ⟨u,h,b⟩ := v
  obtain ⟨p,j,k⟩ := h.between
  obtain ⟨l,t,sum,le⟩ := radius_positive_slack p u j.1 j.2
  exact ⟨p,k,g.upper _ _ hx hz _ _ le (g.triangle _ _ _ hx hy hz _ _ _ sum b (n l))⟩

theorem Rounded.change (g : PreGauge D d) (hx : M.mem x D.carrier)
    (hy : M.mem y D.carrier) (ha : M.mem a D.carrier) (hz : M.mem z D.carrier)
    (v : Rounded M d x y q) (m : Near M d x a) (n : Near M d y z) : Rounded M d a z q :=
  ((((v.change_right D g hx hy hz n).symm D g hx hz).change_right D g hz hx ha m).symm D g hz ha)

theorem Cap.change (g : PreGauge D d) (hx : M.mem x D.carrier)
    (hy : M.mem y D.carrier) (ha : M.mem a D.carrier) (hz : M.mem z D.carrier)
    (m : Near M d x a) (n : Near M d y z) :
    Cap M d x y c q ↔ Cap M d a z c q :=
  or_congr Iff.rfl ⟨fun h => Rounded.change D g hx hy ha hz h m n,fun h =>
    Rounded.change D g ha hz hx hy h (m.symm D g hx ha) (n.symm D g hy hz)⟩

theorem Cap.upper (v : Cap M d x y c q) (le : q.le r) : Cap M d x y c r :=
  v.imp (fun n k => n (le_radius le k)) (fun u => u.upper le)

theorem Cap.round (v : Cap M d x y c q) : ∃ u, Strict u q ∧ Cap M d x y c u := by
  rcases v with h|⟨a,t,p⟩
  · obtain ⟨u,e,l⟩ := Strict.between (q := c) (r := q) ⟨(radius_le_total c q).resolve_right h,h⟩
    exact ⟨u,l,.inl e.2⟩
  · obtain ⟨u,e,l⟩ := t.between
    exact ⟨u,l,.inr ⟨_,e,p⟩⟩

theorem Cap.triangle (g : PreGauge D d) (hx : M.mem x D.carrier)
    (hy : M.mem y D.carrier) (hz : M.mem z D.carrier) (sum : q.sum r s)
    (v : Cap M d x y c q) (w : Cap M d y z c r) : Cap M d x z c s := by
  rcases v with t|⟨u,hu,p⟩
  · exact .inl (fun a => t (le_radius (sum_lower sum) a))
  rcases w with t|⟨b,hb,k⟩
  · exact .inl (fun a => t (le_radius (sum_lower (reverse_sum sum)) a))
  obtain ⟨f,e⟩ := radius_sum_exists u b
  exact .inr ⟨f,hu.sum hb e sum,g.triangle _ _ _ hx hy hz _ _ _ e p k⟩

theorem Cap.test (g : PreGauge D d) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (le : q.le c) (v : Cap M d x y c q) : q.small d x y := by
  obtain ⟨u,h,t⟩ := v.resolve_left (fun a => a le)
  exact g.upper _ _ hx hy _ _ h.1 t

theorem Cap.control (g : PreGauge D d) (ha : M.mem a D.carrier) (q c : Radius M) :
    ∃ p : Radius M, ∀ x, M.mem x D.carrier → Cap M d D.id x c p →
      Cap M d D.id (turn D a x) c q := by
  obtain ⟨r,b⟩ := smaller_radius q
  obtain ⟨s,h⟩ := g.control _ ha r
  obtain ⟨p,u,v⟩ := meet_radius s c
  exact ⟨p,fun x hx t => .inr ⟨r,b,h _ hx
    (g.upper _ _ D.unit_mem hx _ _ u (t.test D g D.unit_mem hx v))⟩⟩

theorem Cap.detect (g : PreGauge D d) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (h : ¬Near M d x y) (c : Radius M) :
    ∃ p r : Radius M, p.sum p r ∧ ¬Cap M d x y c r := by
  apply Classical.byContradiction
  intro n
  apply h
  intro q
  obtain ⟨u,a,b⟩ := meet_radius q c
  obtain ⟨p,r,sum,e⟩ := two_steps u
  have v : Cap M d x y c r := Classical.byContradiction (fun k => n ⟨p,r,sum,k⟩)
  exact g.upper _ _ hx hy _ _ (le_radius e a) (v.test D g hx hy (le_radius e b))

end IU1796.History
