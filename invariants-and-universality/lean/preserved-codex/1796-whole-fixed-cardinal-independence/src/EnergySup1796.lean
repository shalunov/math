import PriceGraph1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {o : Curve s} {W B : M.obj} {x : Vec s W} {a : MagnitudeCut s}

theorem Bound.attains (h : Bound o B x a) : ∃ b, Energy o B x b := by
  obtain ⟨F,f⟩ := bank_exists s W
  obtain ⟨E,e⟩ := score_graph f
  obtain ⟨H,b⟩ := price_graph f e o B
  obtain ⟨L,l⟩ := M.cut s.R (push F (push s.R (push H (push E (push x.raw (M.env s.f))))))
    (fun u => ∃ w c v, M.mem w (u 1) ∧ M.mem c (u 2) ∧ M.mem v (u 2) ∧
      M.atPair (u 3) w c ∧ Ground.Mult M (u 4) (u 5) w v ∧ Ground.Mult M (u 6) c (u 0) v)
    (by unfold Ground.Mult; sets16410)
  change ∀ d, M.mem d L ↔ M.mem d s.R ∧ ∃ w c v, M.mem w F ∧ M.mem c s.R ∧ M.mem v s.R ∧
      M.atPair H w c ∧ Ground.Mult M E x.raw w v ∧ Ground.Mult M s.f c d v at l
  have up (y : MagnitudeCut s) (t : Bound o B x y) : ∀ d, M.mem d L → M.sub y.obj d := by
    intro d hd
    obtain ⟨r,w,c,v,hw,hc,hv,j,k,u⟩ := (l _).mp hd
    obtain ⟨w,rfl⟩ := (f _).mp hw
    obtain rfl := (e x w _ hv).mp k
    have p := t w _ ((b w ⟨c,hc⟩).mp j)
    have z : (⟨c,hc⟩ : MagnitudeCut s) + ⟨d,r⟩ = score x w :=
      MagnitudeCut.unique ((val_plus ⟨c,hc⟩ ⟨d,r⟩).mp u)
    rw [← z] at p
    exact val_cancel_add _ p
  obtain ⟨u,t,m,j⟩ := cut_sup s.coeff.add.1 ((s.coeff.line _).mp a.valid)
    (fun _ v => (s.coeff.line _).mp ((l _).mp v).1) (up a h)
  let r : MagnitudeCut s := ⟨u,(s.coeff.line _).mpr t⟩
  refine ⟨r,?_,fun y hy => j _ ((s.coeff.line _).mp y.valid) (up _ hy)⟩
  intro w c p
  rcases val_compare (score x w) c with k|k
  · exact val_trans k (val_left _ _)
  obtain ⟨d,hd⟩ := val_diff k
  have g : d ≤ r := m _ ((l _).mpr ⟨d.valid,_,_,_,f.contains w,c.valid,(score x w).valid,
    (b w c).mpr p,(e x w _ (score x w).valid).mpr rfl,
    (val_plus c d).mpr (congrArg MagnitudeCut.obj hd)⟩)
  rw [← hd]
  exact val_add (val_refl _) g

def Length (o : Curve s) (B : M.obj) (x : Vec s W) (a : MagnitudeCut s) :=
  Energy o B x (o.atCut a)

end IU1796.Lower
