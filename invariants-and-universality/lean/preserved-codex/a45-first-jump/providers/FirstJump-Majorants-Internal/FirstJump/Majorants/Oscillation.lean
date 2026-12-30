import FirstJump.Majorants.Upcross
/-! Monotonicity, unbounded trading on oscillating tapes, and a thin cover. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Rounding Energy Cubical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}


def Often (P : N M → Prop) := ∀ n, ∃ i, n ≤ i ∧ P i
def Oscillates (g : Fn M) (h q a : N M) (x : Real M) :=
  Often (Buy g h q a x) ∧ Often (Sell g h q a x)

def rank (c : N M) := if hi c = 0 then ev (lo c) else S (ev (lo c))

theorem rankD (v : Num A i) : Num A (fun z => rank (i z)) :=
  Num.cond (v.hi.eq (Num.const _)) (v.lo.add v.lo) (v.lo.add v.lo).s

theorem trade_mono (g : Fn M) (h q a : N M) (x : Real M) (i c : N M) :
    lo c ≤ lo (trade g h q a x i c) ∧ rank c ≤ rank (trade g h q a x i c) := by
  unfold trade
  split
  · rename_i z
    split
    · simp only [rank,z,lo_cp,hi_cp,ite_true,ite_eq_right nz]
      exact ⟨refl _,.inr (next _)⟩
    exact ⟨refl _,refl _⟩
  rename_i z
  split
  · simp only [rank,z,lo_cp,hi_cp,ite_true,ite_false,evS]
    exact ⟨.inr (next _),.inr (next _)⟩
  exact ⟨refl _,refl _⟩

theorem state_mono (v : Inside g) (h q a : N M) (x : Real M) (l : m ≤ n) :
    lo (state g h q a x m) ≤ lo (state g h q a x n) ∧
    rank (state g h q a x m) ≤ rank (state g h q a x n) := by
  obtain ⟨t,rfl⟩ := apart l
  apply D.ind (r:=fun t => lo (state g h q a x m) ≤ lo (state g h q a x (plus m t)) ∧
    rank (state g h q a x m) ≤ rank (state g h q a x (plus m t))) _ _ _ t
  · have c := stateD (FnV.fixed v) (Num.const h) (Num.const q) (Num.const a) (RV.const x)
      ((Num.const m).add (Num.norm (V.root M)))
    exact ((Num.const _).le c.lo).and ((Num.const _).le (rankD c))
  · rw [p0]
    exact ⟨refl _,refl _⟩
  intro i e
  rw [ps,state_step v]
  have y := trade_mono g h q a x (plus m i) (state g h q a x (plus m i))
  exact ⟨ll e.1 y.1,ll e.2 y.2⟩

theorem rank_hold {d : N M} (e : rank c = rank d) : hi c = 0 ↔ hi d = 0 := by
  have w (a b : N M) : ev a ≠ S (ev b) := by
    intro r
    have y := congrArg (fun i => hi (div2 i)) r
    simp only [div_even,div_odd,hi_cp] at y
    exact nz y.symm
  constructor
  · intro h
    apply Classical.byContradiction
    intro u
    rw [rank,rank,ite_eq_left h,ite_eq_right u] at e
    exact w _ _ e
  intro h
  apply Classical.byContradiction
  intro u
  rw [rank,rank,ite_eq_right u,ite_eq_left h] at e
  exact w _ _ e.symm

theorem growing_rank (v : Inside g) (w : Oscillates g h q a α) (n : N M) :
    ∃ i, rank (state g h q a α n) < rank (state g h q a α i) := by
  let C := state g h q a α
  apply Classical.byContradiction
  intro b
  have same (i : N M) (e : n ≤ i) : rank (C n) = rank (C i) :=
    anti (state_mono v _ _ _ _ e).2 ((total _ _).resolve_right (fun z => b ⟨i,z⟩))
  by_cases z : hi (C n) = 0
  · obtain ⟨i,e,d⟩ := w.1 n
    have j : hi (C i) = 0 := (rank_hold (same i e)).mp z
    have t := (rank_hold (same (S i) (ll e (.inr (next i))))).mp z
    unfold C at j t
    rw [state_step v,trade,ite_eq_left j,ite_eq_left d,hi_cp] at t
    exact nz t
  obtain ⟨i,e,d⟩ := w.2 n
  have j : ¬ hi (C i) = 0 := fun r => z ((rank_hold (same i e)).mpr r)
  apply z
  apply (rank_hold (same (S i) (ll e (.inr (next i))))).mpr
  unfold C at j ⊢
  rw [state_step v,trade,ite_eq_right j,ite_eq_left d,hi_cp]

theorem frequent_excess (v : Inside g) (w : Oscillates g h q a α) (k : N M) :
    ∃ n, Excess g h q a k n α := by
  let P := fun j => ∃ i, j ≤ rank (state g h q a α i)
  have p : LocalPred M P := fun {Γ A j} l =>
    D.exN (l.up.le (rankD (stateD (FnV.fixed v) (Num.const _) (Num.const _)
      (Num.const _) (RV.const _) (Num.norm (V.last A)))))
  have u : ∀ j, P j := by
    intro j
    apply D.ind (r:=P) (p (Num.norm (V.root _))) ⟨0,zle _⟩ _ j
    rintro i ⟨n,d⟩
    obtain ⟨m,t⟩ := growing_rank v w n
    exact ⟨m,Sle.mpr (llt d t)⟩
  obtain ⟨i,l⟩ := u (ev (pow (S (plus q k))))
  refine ⟨i,(total _ _).resolve_right (fun r => ?_)⟩
  apply nlt l
  unfold rank
  split
  · exact trans (next _) (evlt r)
  exact evlt r

theorem crossing_small (v : Brackets g) (u : Coherent g) (h : N M) (r : a ≤ pow q) :
    ∃ B, Small B ∧ ∀ x, Oscillates g h q a x → AllOpen B x := by
  let i := Num.norm (V.root M)
  obtain ⟨B,d⟩ := mark_set (fun k w => Excess g h q a k (lo w) (sample w))
    (excessD v.inside _ _ _ i.lo i.hi.lo (sampleD i.hi))
  refine ⟨B,(small_iff B).mpr ?_,?_⟩
  · intro k n
    apply ll _ (excess_count v u h r k n)
    apply stretch_mono
    apply (hit_count B k n).subset (size_card (P:=Excess g h q a k n)
      (fun x => excessD v.inside _ _ _ (Num.const _) (Num.const _) x) _)
    rintro _ ⟨x,rfl,w,l,s,t⟩
    have e := excess_local v.inside h q a k _ _ x ((sample_mem _).same t) ((d k w).mp s)
    exact ⟨_,rfl,ll e (state_mono v.inside _ _ _ _ l).1⟩
  intro x w k
  obtain ⟨n,s⟩ := frequent_excess v.inside w k
  refine ⟨Cyl x n,(d _ _).mpr ?_,own _ _⟩
  rw [Cyl,lo_tab]
  exact excess_local v.inside _ _ _ _ _ _ _ (agreeCyl (sample_mem (Cyl x n))) s

theorem osc_thin (v : Brackets g) (u : Coherent g) (c : Cube g) (h q a k : N M) :
    Thin (Oscillates g h q a) k := by
  by_cases r : a ≤ pow q
  · obtain ⟨B,s,d⟩ := crossing_small v u h r
    exact ⟨B,(bound_iff _ _).mpr ((small_iff _).mp s k),fun x t => d x t k⟩
  obtain ⟨B,s,_⟩ := crossing_small (q:=q) v u h (zle _)
  refine ⟨B,(bound_iff _ _).mpr ((small_iff _).mp s k),fun x t => ?_⟩
  obtain ⟨n,_,l⟩ := t.2 0
  exact (r (ll (.inr l) (c _ _))).elim

end FirstJump.Majorants.Internal
