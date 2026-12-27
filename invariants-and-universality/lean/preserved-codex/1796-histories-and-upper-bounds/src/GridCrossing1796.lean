import GridCardinals1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q x n D : M.obj}

theorem frac_num_ge (a : Radius M) (n : M.obj) (hn : M.mem n M.omega) (e : n ≠ M.empty) :
    ∃ d, ∃ hd : M.mem d M.omega, ∃ p : d ≠ M.empty, (Radius.mk n d hn hd e p).le a := by
  obtain ⟨A,u⟩ := M.cartesian n a.den
  obtain ⟨d,hd,f⟩ := finite_radius_product hn a.denNat u
  obtain ⟨l,w⟩ := product_point u e a.denPos
  have pos : d ≠ M.empty := by
    obtain ⟨g,m,_⟩ := f
    exact nonempty_set (m.2 _ w).1
  obtain ⟨B,v⟩ := M.cartesian a.num d
  exact ⟨d,hd,pos,A,B,u,v,ZFCModel.trans (small_of_equinum f) (into_product v a.numPos)⟩

theorem frac_den_ge (a : Radius M) (hd : M.mem D M.omega) (e : D ≠ M.empty) :
    ∃ n, ∃ hn : M.mem n M.omega, ∃ p : n ≠ M.empty, a.le (Radius.mk n D hn hd p e) := by
  obtain ⟨i,t,m,h⟩ := frac_num_ge (reciprocal a) D hd e
  exact ⟨i,t,m,reverse_le h⟩

theorem le_numerator {i j : M.obj} (h : M.sub i j) (hi : M.mem i M.omega)
    (hj : M.mem j M.omega) (hd : M.mem D M.omega) (p : i ≠ M.empty)
    (q : j ≠ M.empty) (e : D ≠ M.empty) :
    (Radius.mk i D hi hd p e).le (Radius.mk j D hj hd q e) := by
  obtain ⟨A,u⟩ := M.cartesian i D
  obtain ⟨B,v⟩ := M.cartesian j D
  exact ⟨A,B,u,v,product_atMost u v (sub_bound h) (M.refl_bound _)⟩

/-- Cross a nonzero cut between two consecutive numerators at a common
    denominator. The lower numerator can be made arbitrarily large in M. -/
theorem grid_crossing (q : Fractions M Q) (s : UpperCut M Q x) (pos : x ≠ Q)
    (hn : M.mem n M.omega) (ne : n ≠ M.empty) :
    ∃ j d, ∃ hj : M.mem j M.omega, ∃ hd : M.mem d M.omega, ∃ v : j ≠ M.empty,
      ∃ e : d ≠ M.empty, M.sub n j ∧
        ¬M.mem (frac (Radius.mk j d hj hd v e)) x ∧
        M.mem (frac (Radius.mk (M.succ j) d (M.laws.infinity.1.2 _ hj) hd (M.succ_ne j) e)) x := by
  have non : ∃ a : Radius M, ¬M.mem (frac a) x := by
    apply Classical.byContradiction
    intro k
    refine pos (M.laws.ext _ _ (fun z => ⟨s.sub _,?_⟩))
    intro hz
    obtain ⟨a,rfl⟩ := (q _).mp hz
    exact Classical.byContradiction (fun m => k ⟨a,m⟩)
  obtain ⟨a,ha⟩ := non
  obtain ⟨d,hd,e,l⟩ := frac_num_ge a n hn ne
  obtain ⟨b,hb⟩ := s.finite
  obtain ⟨m,hm,f,t⟩ := frac_den_ge b hd e
  obtain ⟨C,c⟩ := M.cut M.omega (push d (push x (M.env M.empty)))
    (fun u => u 0 ≠ u 3 ∧ M.atPair (u 2) (u 0) (u 1)) (by sets16410)
  change ∀ i, M.mem i C ↔ M.mem i M.omega ∧ i ≠ M.empty ∧ M.atPair x i d at c
  have hC := (c m).mpr ⟨hm,f,s.upper _ _ t hb⟩
  obtain ⟨i,hi,j0⟩ := M.laws.foundation _ (nonempty_set hC)
  obtain ⟨o,g,r⟩ := (c _).mp hi
  obtain ⟨j,hj,rfl⟩ := (M.pred i o).resolve_left g
  have no : ¬M.sub (M.succ j) n := fun h =>
    ha (s.upper _ _ (le_radius (le_numerator h o hn hd g ne e) l) r)
  have sub : M.sub n j := by
    rcases M.omega_ord.2.2 _ _ hn hj with rfl|k|k
    · exact fun _ h => h
    · exact M.omega_ord.2.1 _ hj _ k
    · exact (no (succ_inside k (ord_mem M.omega_ord hn))).elim
  obtain ⟨y,hy⟩ := nonempty_of_ne ne
  have v := nonempty_set (sub _ hy)
  exact ⟨j,d,hj,hd,v,e,sub,fun p => j0 j ((M.mem_succ _ _).mpr (.inr rfl))
    ((c _).mpr ⟨hj,v,p⟩),r⟩

end IU1796.History
