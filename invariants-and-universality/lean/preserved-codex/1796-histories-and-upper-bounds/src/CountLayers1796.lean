import PowerOrder1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {n i j P W f : M.obj}

/-- An actual bijection that puts the new layer first and shifts
    every old entry by the model's offset n. -/
theorem layer_step (h : M.Product n i P) (p : M.Product n (M.succ i) W)
    (v : M.Equinum P j) (hj : M.mem j M.omega) (s : NatOffset M n f) :
    M.Equinum W (M.app f j) := by
  obtain ⟨g,m,l,o⟩ := v
  obtain ⟨Z,d⟩ := M.relate W (M.app f j) (push i (push g (M.env f)))
    (fun b => b 0 = M.ordered (b 1) (b 2) ∨ ∃ k, M.atPair (b 3) (b 0) k ∧
      M.atPair (b 4) k (b 1)) (by sets16410)
  change M.Rel W (M.app f j) Z (fun x y => x = M.ordered y i ∨
    ∃ k, M.atPair g x k ∧ M.atPair f k y) at d
  have last (a) (ha : M.mem a n) := prod_hit p ha ((M.mem_succ _ _).mpr (.inr rfl))
  have prev (x) (hx : M.mem x P) : M.mem x W := by
    obtain ⟨a,b,u,v,rfl⟩ := (h _).mp hx
    exact prod_hit p u ((M.mem_succ _ _).mpr (.inl v))
  have sep {x a} (hx : M.mem x P) (e : x = M.ordered a i) : False := by
    obtain ⟨b,c,_,k,rfl⟩ := (h _).mp hx
    exact not_self M _ ((ordered_inj e).2 ▸ k)
  have nj {x} (hx : M.mem x P) := M.omega_ord.1 _ hj _ (m.2 _ hx).1
  obtain ⟨z,r,t⟩ := ZFCModel.select d (fun x hx => by
    obtain ⟨a,b,u,v,rfl⟩ := (p _).mp hx
    rcases (M.mem_succ _ _).mp v with w|rfl
    · have hy := prod_hit h u w
      have g' := m.2 _ hy
      have f' := (s.map.2 _ (nj hy)).2
      exact ⟨_,(nat_offset_partition s hj _).mpr (.inr ⟨_,g'.1,f'⟩),.inr ⟨_,g'.2,f'⟩⟩
    · exact ⟨_,(nat_offset_partition s hj _).mpr (.inl u),.inl rfl⟩)
  have read {a} (ha : M.mem a n) : M.app z (M.ordered a i) = a := by
    rcases t _ (last _ ha) with k|⟨_,k,_⟩
    · exact (ordered_inj k).1.symm
    · exact (sep (pair_domain m k).1 rfl).elim
  have old {x} (hx : M.mem x P) : M.app z x = M.app f (M.app g x) := by
    rcases t _ (prev _ hx) with k|⟨_,k,w⟩
    · exact (sep hx k).elim
    · rw [map_at m k,map_at s.map w]
  have casesW (x) (hx : M.mem x W) : M.mem x P ∨ ∃ a, M.mem a n ∧ x = M.ordered a i := by
    obtain ⟨a,b,u,v,rfl⟩ := (p _).mp hx
    exact ((M.mem_succ _ _).mp v).elim (fun w => .inl (prod_hit h u w))
      (fun e => .inr ⟨a,u,by rw [e]⟩)
  refine ⟨z,r,?_,?_⟩
  · intro x y hx hy e
    rcases casesW x hx with h1|⟨a,ha,rfl⟩ <;> rcases casesW y hy with h2|⟨b,hb,rfl⟩
    · rw [old h1,old h2] at e
      exact l _ _ h1 h2 (nat_offset_injective s _ _ (nj h1) (nj h2) e)
    · rw [old h1,read hb] at e
      exact (nat_offset_disjoint s (nj h1) (e.symm ▸ hb)).elim
    · rw [read ha,old h2] at e
      exact (nat_offset_disjoint s (nj h2) (e ▸ ha)).elim
    · rw [read ha,read hb] at e
      rw [e]
  · intro y hy
    rcases (nat_offset_partition s hj _).mp hy with b|⟨k,hk,h'⟩
    · exact ⟨_,last _ b,read b⟩
    · obtain ⟨x,hx,v'⟩ := o _ hk
      exact ⟨x,prev _ hx,by rw [old hx,v',map_at s.map h']⟩

end IU1796.History
