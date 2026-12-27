import IU885ImageLaw

/-! Cross-multiplication bounds for strict lower cuts, including the two
zero cases. All scalars below are pairs of the structure's naturals. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF IU822Internal.Fair
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {x y z p : M} {r s t : Price M}

theorem price_frac (l : t < 1) : IU845.Frac ωₘ (code t) :=
  ⟨_,_,nat822.mp t.frac.1,nat822.mp t.frac.2.1,(lt_one _).mp l,op_spec.mpr rfl⟩

theorem price_positive (a : 0 < t) (l : t < 1) : PositiveTest (code t) :=
  ⟨price_frac l,_,_,op_spec.mpr rfl,IU822Internal.Budget.Num.nz ((Q.pos_iff _).mp a)⟩

theorem price_eq (h : code r = code t) : r = t := by
  obtain ⟨u,v⟩ := op_inj h
  exact Q.ext (IU822Internal.Budget.Num.ext u) (IU822Internal.Budget.Num.ext v)

theorem price_small (u : IU845.UnitCut ωₘ x) (a : code t ∈ₘ x) : t < 1 := by
  obtain ⟨s,e,l⟩ := frac822 (u.1 _ a)
  exact price_eq e ▸ l

theorem price_down (u : IU845.UnitCut ωₘ x) (a : code t ∈ₘ x) (k : r ≤ t) :
    code r ∈ₘ x := by
  obtain ⟨q,j,l⟩ := (u.2 _ (u.1 _ a)).mp a
  obtain ⟨s,rfl,_⟩ := frac822 (u.1 _ j)
  exact (u.2 _ (price_frac (lt_of_le_of_lt k (price_small u a)))).mpr
    ⟨_,j,(less_price r s).mpr (lt_of_le_of_lt k ((less_price t s).mp l))⟩

theorem price_sum_bound (e : IU845.CutSum ωₘ x y z)
    (a : IU845.UnitCut ωₘ x) (b : IU845.UnitCut ωₘ y)
    (j : ¬code r ∈ₘ x) (k : ¬code s ∈ₘ y) (l : r+s ≤ t) : ¬code t ∈ₘ z := by
  intro i
  rcases e with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,_,_,_,d⟩
  · apply k (price_down b i _)
    exact le_trans (by simpa only [zero_add] using Q.add_le_add r.nonneg (le_refl s)) l
  · apply j (price_down a i _)
    exact le_trans (by simpa only [add_zero] using Q.add_le_add (le_refl r) s.nonneg) l
  obtain ⟨_,p,q,c,d',hp,hq,u,v⟩ := (d _).mp i
  obtain ⟨o,rfl,_⟩ := frac822 (a.1 _ hp)
  obtain ⟨w,rfl,_⟩ := frac822 (b.1 _ hq)
  obtain ⟨rfl,rfl⟩ := sum_unique u (sum_pair o w)
  have f : o ≤ r := Q.not_lt.mp (fun m => j (price_down a hp m.le))
  have g : w ≤ s := Q.not_lt.mp (fun m => k (price_down b hq m.le))
  exact (not_lt_of_ge ((Q.add_le_add f g).trans l)) ((below_price t (o+w)).mp v)

theorem disjoint_bound (e : IU845.CutSum ωₘ x y z) (a : code r ∈ₘ x)
    (b : code s ∈ₘ y) : r + s < 1 := by
  rcases e with ⟨v,_⟩|⟨v,_⟩|⟨_,_,_,_,_,d,_⟩
  · exact (v _ a).elim
  · exact (v _ b).elim
  exact (lt_one _).mpr (d _ _ a b _ _ (sum_pair r s))

noncomputable def half (M : Type u) [lang.Structure M] [ZF M] : Price M :=
  ⟨1,1+1,add_pos (0 : Amount M).npos (0 : Amount M).npos⟩

theorem half_lt (M : Type u) [lang.Structure M] [ZF M] : half M < 1 := by
  rw [Q.lt_iff]
  change (1 : Amount M) * 1 < 1 * (1+1)
  rw [one_mul,one_mul]
  exact lt_add_of_pos_right _ (0 : Amount M).npos

theorem two_halves (M : Type u) [lang.Structure M] [ZF M] : 1 ≤ half M + half M := by
  apply le_trans _ (Q.add_same 1 1 (half M).pos).2
  change (1 : Amount M) * (1+1) ≤ (1+1) * 1
  rw [one_mul,mul_one]

end InvariantsUniversality.Internal884.Q885.Transfer
