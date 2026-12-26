import SINBalancedPivot16410

/-! A factor in a word of total mass below 2^-n is itself at level
at least n+1. The receiver uses actual allocation of that factor and
true monotonicity on the model's own omega. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

theorem dyadic_order_forward {f : M.obj} (D : DyadicDenominators M f) :
    ∀ i j, M.mem j M.omega → M.mem i j → M.mem (M.app f i) (M.app f j) := by
  let P j := ∀ i a b, M.mem i j → M.atPair f i a → M.atPair f j b → M.mem a b
  have all : ∀ j, M.mem j M.omega → P j := by
    refine M.induct (M.env f)
      (fun s => ∀ i a b, M.mem i (s 0) → M.atPair (s 1) i a → M.atPair (s 1) (s 0) b → M.mem a b)
      (by sets16410) ?_ ?_
    · change P M.empty
      exact fun i _ _ p => (M.laws.empty_spec i p).elim
    · intro j hj ih
      change P j at ih
      change P (M.succ j)
      intro i a b ij ia jb
      rw [← map_at D.map ia,← map_at D.map jb]
      have step := dyadic_strict_growth D hj
      rcases (M.mem_succ j i).mp ij with p|rfl
      · exact M.omega_ord.2.1 _ (D.map.2 _ (M.laws.infinity.1.2 _ hj)).1 _ step _
          (ih i _ _ p (D.map.2 i (M.omega_ord.1 _ hj _ p)).2 (D.map.2 j hj).2)
      · exact step
  intro i j hj hij
  exact all j hj _ _ _ hij (D.map.2 _ (M.omega_ord.1 _ hj _ hij)).2 (D.map.2 j hj).2

theorem cube_basis_nested (G : GroupCode M) {t f : M.obj} (B : NormalCubeBasis G t f) :
    ∀ i j, M.mem j M.omega → M.mem i j → M.sub (M.app f j) (M.app f i) := by
  let P j := ∀ i a b, M.mem i j → M.atPair f i a → M.atPair f j b → M.sub b a
  have all : ∀ j, M.mem j M.omega → P j := by
    refine M.induct (M.env f)
      (fun s => ∀ i a b, M.mem i (s 0) → M.atPair (s 1) i a → M.atPair (s 1) (s 0) b → M.sub b a)
      (by sets16410) ?_ ?_
    · change P M.empty
      exact fun i _ _ p => (M.laws.empty_spec i p).elim
    · intro j hj ih
      change P j at ih
      change P (M.succ j)
      intro i a b ij ia jb
      rw [← map_at B.map ia,← map_at B.map jb]
      rcases (M.mem_succ j i).mp ij with h|e
      · have sub := ih i _ _ h ia (B.map.2 j hj).2
        exact fun x hx => (map_at B.map ia).symm ▸ sub x ((B.next j hj).1 x hx)
      · subst i
        exact (B.next j hj).1
  intro i j hj hij
  exact all j hj _ _ _ hij (B.map.2 _ (M.omega_ord.1 _ hj _ hij)).2 (B.map.2 j hj).2

private theorem succ_eq_or_lt {i j : M.obj} (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (h : M.mem i j) : M.succ i = j ∨ M.mem (M.succ i) j := by
  rcases M.omega_ord.2.2 _ _ (M.laws.infinity.1.2 _ hi) hj with e|l|b
  · exact .inl e
  · exact .inr l
  · rcases (M.mem_succ i j).mp b with l|e
    · exact (not_self M _ (M.omega_ord.2.1 _ hj _ h _ l)).elim
    · exact (not_self M _ (e ▸ h)).elim

theorem allocated_factor_half_level (G : GroupCode M)
    {t basis powers levels len num den alloc i j n x : M.obj}
    (B : NormalCubeBasis G t basis) (D : DyadicDenominators M powers)
    (hn : M.mem n M.omega) (hj : M.mem j M.omega) (hi : M.mem i len)
    (ij : M.atPair levels i j)
    (A : WordAllocation M powers levels len num den alloc)
    (tot : BelowScale M num den (M.app powers n)) (inJ : M.mem x (M.app basis j)) :
    M.mem x (M.app basis (M.succ n)) := by
  obtain ⟨Q,hQ,_,no⟩ := tot
  obtain ⟨S,P,hS,hP,eq⟩ := A.2.2 i j _ hi ij (D.map.2 _ hj).2
  have notDen : ¬M.AtMost (M.app powers j) (M.app powers n) := by
    intro le
    have sub : M.sub S num := fun y hy => ((hS y).mp hy).1
    exact no (ZFCModel.trans (sym_bound eq) (product_atMost hP hQ (sub_bound sub) le))
  have level : M.mem n j := by
    rcases M.omega_ord.2.2 _ _ hj hn with e|le|gt
    · exact (notDen (e ▸ M.refl_bound _)).elim
    · exact (notDen (sub_bound (M.omega_ord.2.1 _ (D.map.2 _ hn).1 _
        (dyadic_order_forward D j n hn le)))).elim
    · exact gt
  rcases succ_eq_or_lt hn hj level with eql|p
  · exact eql.symm ▸ inJ
  · exact cube_basis_nested G B _ _ hj p _ inJ

end IU16410.SINMetric

#print axioms IU16410.SINMetric.dyadic_order_forward
#print axioms IU16410.SINMetric.cube_basis_nested
#print axioms IU16410.SINMetric.allocated_factor_half_level
