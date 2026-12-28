import IU13BDigitAdvance

namespace IU13B1.Digit
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}

theorem across (h : Spin M M.empty u) (l : Spin M M.empty v) (hj : M.mem j M.omega)
    (z : Both M u v M.empty j) (i) (hi : M.mem i M.omega)
    (e : M.mem i (M.succ j)) : Both M u v i j := by
  let A := fun t : Nat → M.obj => ∀ a, a = M.succ (t 1) → M.mem (t 0) a →
    ∃ n, M.mem n (t 4) ∧ Place M (t 2) (t 0) (t 1) n ∧ Place M (t 3) (t 0) (t 1) n
  have d : M.D A := by unfold A Place; sets16410
  refine M.induct (push j (push u (push v (M.env M.omega)))) A d (fun _ _ _ => z) ?_
    i hi _ rfl e
  rintro k hk a _ rfl m
  change M.mem (M.succ k) (M.succ j) at m
  have lt : M.mem k j := by
    rcases (M.mem_succ _ _).mp m with t|t
    · exact M.omega_ord.2.1 _ hj _ t _ ((M.mem_succ _ _).mpr (.inr rfl))
    rw [← t]
    exact (M.mem_succ _ _).mpr (.inr rfl)
  have p : Both M u v k j := a _ rfl ((M.mem_succ _ _).mpr (.inl lt))
  have b := move h l hk hj p (s := j) (t := k) (.inl ⟨lt,rfl⟩)
  exact move h l hj hk b (.inr (.inl ⟨lt,_,rfl,rfl⟩))

theorem column (h : Spin M M.empty u) (l : Spin M M.empty v)
    (j) (hj : M.mem j M.omega) : Both M u v M.empty j := by
  let A := fun t : Nat → M.obj => ∃ n, M.mem n (t 4) ∧ Place M (t 1) (t 3) (t 0) n ∧ Place M (t 2) (t 3) (t 0) n
  have d : M.D A := by unfold A Place; sets16410
  refine M.induct (push u (push v (push M.empty (M.env M.omega)))) A d
    ⟨_,M.laws.infinity.1.1,h.1,l.1⟩ ?_ j hj
  intro k hk z
  have p := across h l hk z k hk ((M.mem_succ _ _).mpr (.inr rfl))
  exact move h l hk hk p (.inr (.inr ⟨rfl,_,rfl,rfl⟩))

theorem cover (h : Spin M M.empty u) (l : Spin M M.empty v)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega) : Both M u v i j := by
  rcases M.omega_ord.2.2 _ _ hi hj with e|e|e
  · exact across h l hj (column h l _ hj) i hi ((M.mem_succ _ _).mpr (.inr e))
  · exact across h l hj (column h l _ hj) i hi ((M.mem_succ _ _).mpr (.inl e))
  have p := across h l hi (column h l _ hi) j hj ((M.mem_succ _ _).mpr (.inl e))
  exact move h l hj hi p (.inl ⟨e,rfl⟩)

end IU13B1.Digit
