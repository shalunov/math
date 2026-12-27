import RealPositiveHost1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {A B C V : M.obj}

/-- No cardinal successor assumption. Even a pair of arbitrary subsets
    of K fits inside the internal power set cardinal. -/
theorem countable_pair (c : M.CountablePower V) (p : M.Product A B C)
    (a : M.AtMost A V) (b : M.AtMost B V) : M.AtMost C V := by
  obtain ⟨T,t⟩ := M.cartesian V V
  obtain ⟨F,h,e⟩ := c
  refine ZFCModel.trans (product_bound p t a b) (ZFCModel.trans ?_ (small_of_equinum e))
  obtain ⟨R,r⟩ := M.relate T F (push M.empty (M.env M.one))
    (fun s => ∃ x y, s 0 = M.ordered x y ∧ M.atPair (s 1) (s 2) x ∧ M.atPair (s 1) (s 3) y)
    (by sets16410)
  change M.Rel T F R (fun z f => ∃ x y, z = M.ordered x y ∧ M.atPair f M.empty x ∧
    M.atPair f M.one y) at r
  apply disjoint_codes r
  · intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (t _).mp hz
    obtain ⟨f,m,g⟩ := constant_graph M.omega hx
    obtain ⟨u,n,d⟩ := change_one m hy M.one
    have o := M.laws.infinity.1.1
    have j : M.mem M.one M.omega := M.laws.infinity.1.2 _ o
    exact ⟨u,(h _).mpr n,x,y,rfl,
      ((d _ o).2 (Ne.symm (M.succ_ne _)) |>.trans (g _ o)) ▸ (n.2 _ o).2,
      ((d _ j).1 rfl) ▸ (n.2 _ j).2⟩
  · rintro _ _ f _ _ hf ⟨x,y,rfl,q,u⟩ ⟨i,j,rfl,v,w⟩
    have m := (h _).mp hf
    rw [← map_at m q,← map_at m v,← map_at m u,← map_at m w]

theorem double_power (p : M.Product A B C) (a : M.AtMost A (M.power M.K))
    (b : M.AtMost B (M.power M.K)) : M.AtMost C (M.power M.K) :=
  countable_pair (count_power M.laws.K_spec.1 (antisymm (M.refl_bound _) (M.refl_bound _))) p a b

theorem power_low (M : ZFCModel.{0}) : M.AtMost M.K (M.power M.K) :=
  sub_bound (fun _ hx => (M.laws.power_spec _ _).mpr (M.laws.K_spec.1.1.1.1 _ hx))

end IU1796.History
