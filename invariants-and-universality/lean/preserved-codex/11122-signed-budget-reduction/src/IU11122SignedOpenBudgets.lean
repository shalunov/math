import IU11122SignedRegularEvents

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

theorem empty_measurable_line (sig : Sigma V.toSets S c) : V.mem V.empty c :=
  sig.2.2.1 _ _ _ sig.2.1 sig.2.1
    (fun y => iff_of_false (V.laws.empty_spec y) (fun h => h.2 h.1))

theorem empty_line_small (pr : Probability V.toSets S c η) (n : V.obj) :
    Small V η V.empty n := by
  unfold Small
  rw [pr.2.2.2.1]
  exact V.laws.empty_spec _

/-- Row m+i covers the i-th event. Before m the two components
are empty. This shifts the budget without changing the dyadic clock. -/
def OpenBudgetRow (V : ZFCModel.{0}) (S η f d m n t : V.obj) :=
  (V.mem n m ∧ t = V.ordered V.empty V.empty) ∨
    ∃ i a u w k, V.mem i V.omega ∧ NatAdd V.toSets m i n ∧ V.atPair f i a ∧
      t = V.ordered u w ∧ OpenOnLine V S u ∧ V.sub a u ∧
      (∀ z, V.mem z u → ¬ V.mem z a → V.mem z w) ∧
      V.atPair d (V.succ n) k ∧ GuardedSmall V η w k

theorem dOpenBudgetRow (V : ZFCModel.{0}) (S η f d m n t : Nat) :
    V.D (fun z => OpenBudgetRow V (z S) (z η) (z f) (z d) (z m) (z n) (z t)) := by
  unfold OpenBudgetRow
  repeat' first | apply dOpenOnLine | apply dGuardedSmall | apply liftNatAdd | apply D.sub |
    apply D.atom | apply D.atPair | apply D.orderedEq | apply D.neg | apply D.some |
    apply D.both | apply D.either | apply D.every | apply D.imp | apply liftatPair |
    apply liftatom | apply lifteq | apply tIndex | apply tOmega | apply tEmpty |
    apply tOrdered | apply tSucc

theorem open_budget_rows (pr : Probability V.toSets S c η)
    (mf : V.Map f V.omega c) (reg : ∀ n, V.mem n V.omega → LineRegular V S c η (V.app f n))
    (dy : Dyadic V d) (m : N V) :
    ∃ g h, V.Map g V.omega c ∧ V.Map h V.omega c ∧ ∀ n, V.mem n V.omega →
      OpenBudgetRow V S η f d m.val n (V.ordered (V.app g n) (V.app h n)) := by
  obtain ⟨T,prod⟩ := V.cartesian c c
  obtain ⟨r,rel⟩ := V.relate V.omega T
    (push S (push η (push f (push d (V.env m.val)))))
    (fun z => OpenBudgetRow V (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) (z 1))
    (dOpenBudgetRow V 5 6 7 8 9 0 1)
  change V.Rel V.omega T r (OpenBudgetRow V S η f d m.val) at rel
  obtain ⟨z,mz,sel⟩ := select rel (by
    intro n mn
    let j : N V := ⟨n,mn⟩
    by_cases lt : j < m
    · have em := empty_measurable_line pr.1
      exact ⟨_,(prod _).mpr ⟨_,_,em,em,rfl⟩,.inl ⟨N.lt.mp lt,rfl⟩⟩
    obtain ⟨i,eq⟩ := gap (le_of_not_gt lt)
    have sn := V.laws.infinity.1.2 _ mn
    have pos := dy.pos (⟨V.succ n,sn⟩ : N V)
    obtain ⟨u,v,w,mu,ou,_,_,mw,sm,au,av,err⟩ := (reg _ i.num).2 _ pos
    refine ⟨_,(prod _).mpr ⟨u,w,mu,mw,rfl⟩,.inr ⟨i.val,_,u,w,_,i.num,
      add_iff.mpr (congrArg N.val eq.symm),(mf.2 _ i.num).2,rfl,ou,au,?_,
      (dy.map.2 _ sn).2,(guarded_small_iff pr mw).mpr sm⟩⟩
    exact fun t mt nt => err t mt (av _ ((V.laws.power_spec _ _).mp (pr.1.1 _ mu) _ mt) nt))
  obtain ⟨g,h,mg,mh,rd⟩ := separate_patch_pairs prod mz
  exact ⟨g,h,mg,mh,fun n mn => by rw [← rd n mn]; exact sel n mn⟩

theorem read_open_budget (pr : Probability V.toSets S c η)
    (mf : V.Map f V.omega c) (dy : Dyadic V d) (m : N V)
    (mh : V.Map h V.omega c)
    (rows : ∀ n, V.mem n V.omega →
      OpenBudgetRow V S η f d m.val n (V.ordered (V.app g n) (V.app h n))) :
    Budgeted V η d h ∧ (∀ n, V.mem n V.omega → OpenOnLine V S (V.app g n)) ∧
    (∀ n, V.mem n m.val → V.app h n = V.empty) ∧
    ∀ i : N V, V.sub (V.app f i.val) (V.app g (m+i).val) ∧
      ∀ z, V.mem z (V.app g (m+i).val) → ¬ V.mem z (V.app f i.val) →
        V.mem z (V.app h (m+i).val) := by
  have split (n) (mn : V.mem n V.omega) :
      (V.mem n m.val ∧ V.app g n = V.empty ∧ V.app h n = V.empty) ∨
      ∃ i : N V, n = (m+i).val ∧ OpenOnLine V S (V.app g n) ∧
        V.sub (V.app f i.val) (V.app g n) ∧
        (∀ z, V.mem z (V.app g n) → ¬ V.mem z (V.app f i.val) → V.mem z (V.app h n)) ∧
        Small V η (V.app h n) (V.app d (V.succ n)) := by
    rcases rows _ mn with ⟨lt,eq⟩|⟨i,a,u,w,k,mi,ad,fa,eq,ou,au,err,dk,sm⟩
    · exact .inl ⟨lt,ordered_inj (M := V) eq⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    refine .inr ⟨⟨i,mi⟩,(add_iff (A := m) (B := ⟨i,mi⟩)).mp ad,ou,?_,?_,?_⟩
    · rw [← map_at mf fa] at au
      exact au
    · rw [← map_at mf fa] at err
      exact err
    rw [map_at dy.map dk]
    exact (guarded_small_iff pr (mh.2 _ mn).1).mp sm
  have le (i : N V) : m ≤ m+i := le_add_of_nonneg_right (N.nonneg _)
  refine ⟨?_,?_,?_,?_⟩
  · intro n mn
    rcases split _ mn with ⟨_,_,eq⟩|⟨_,_,_,_,_,sm⟩
    · rw [eq]; exact empty_line_small pr _
    exact sm
  · intro n mn
    rcases split _ mn with ⟨_,eq,_⟩|⟨_,_,op,_⟩
    · rw [eq]; exact open_line_empty _ _
    exact op
  · intro n lt
    rcases split n (V.omega_ord.1 _ m.num _ lt) with ⟨_,_,eq⟩|⟨i,rfl,_⟩
    · exact eq
    exact ((le i).not_gt (N.lt.mpr lt)).elim
  intro i
  rcases split _ (m+i).num with ⟨lt,_⟩|⟨j,eq,_,sub,err,_⟩
  · exact ((le i).not_gt (N.lt.mpr lt)).elim
  obtain rfl : i = j := add_left_cancel (N.ext eq)
  exact ⟨sub,err⟩

end
end IU11122
