import IU11122SafeRecipe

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
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {L : V.obj}

theorem finite_support_window (fin : ∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega)
    (mp : V.Map p V.omega J)
    (row : ∀ i, V.mem i V.omega → V.app p i ≠ openPad V →
      TagPresent V q f n y i (V.app p i))
    (mk : V.mem k V.omega) :
    ∃ W, V.mem W L ∧ WindowFires V f W y ∧ SupportedRow V q W n k p := by
  let test := fun k => ∃ W, V.mem W L ∧ WindowFires V f W y ∧ SupportedRow V q W n k p
  have ind := V.induct (push L (push f (push y (push q (push n (V.env p))))))
    (fun z => ∃ W, V.mem W (z 1) ∧ WindowFires V (z 2) W (z 3) ∧
      SupportedRow V (z 4) W (z 5) (z 0) (z 6))
    (by repeat' first | apply dSupportedRow | apply dWindowFires | apply D.atom | apply D.some | apply D.both)
  have alln : ∀ i, V.mem i V.omega → test i := by
    apply ind
    · exact ⟨_,(fin _).mpr (finite_zero V _),fun _ h => (V.laws.empty_spec _ h).elim,
        fun _ _ h => (V.laws.empty_spec _ h).elim⟩
    intro i mi ih
    change test i at ih
    change test (V.succ i)
    obtain ⟨w,mw,fw,supp⟩ := ih
    by_cases pad : V.app p i = openPad V
    · refine ⟨w,mw,fw,?_⟩
      intro j a m edge ne
      rcases (V.mem_succ _ _).mp m with lt|rfl
      · exact supp j a lt edge ne
      exact (ne ((map_at mp edge).symm.trans pad)).elim
    obtain ⟨t,mt,ft,et⟩ := row i mi pad
    obtain ⟨u,mu,sub,tu,fu⟩ := finite_extend fin mw fw mt ft
    refine ⟨u,mu,fu,?_⟩
    intro j a m edge ne
    rcases (V.mem_succ _ _).mp m with lt|rfl
    · obtain ⟨s,ms,e⟩ := supp _ _ lt edge ne
      exact ⟨s,sub _ ms,e⟩
    rw [← map_at mp edge]
    exact ⟨_,tu,et⟩
  exact alln _ mk

theorem safe_prefix_ceiling (len : LengthGraph V J h)
    (fin : ∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega)
    (safe : SafeParameter V L q J h f y) (hm : 0 < M) (mp : V.Map p V.omega J)
    (row : ∀ i, V.mem i V.omega → V.app p i ≠ openPad V →
      TagPresent V q f M.val y i (V.app p i)) (tot : Totals V h p s) :
    PrefixCeiling V s (frac 1 M) := by
  intro k u mk e hit
  obtain ⟨w,mw,fw,act⟩ := finite_support_window fin mp row mk
  exact safe w mw fw (.inr ⟨_,_,_,_,_,M.num,N.pos.mp hm,mk,mp,act,
    (raw_length_totals len mp).mpr tot,e,hit⟩)

end
end IU11122
