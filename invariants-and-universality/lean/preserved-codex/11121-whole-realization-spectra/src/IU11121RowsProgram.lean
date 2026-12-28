import IU11121RowsPathName
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization IU11122
def Command (V : ZFCModel.{0}) (ω L A T y n : V.obj) :=
  ∀ i, V.mem i ω → ∃ m, V.mem m ω ∧ Query V ω L A T n i m y

theorem run_commands (sp : Space V V.omega x) (L A T y : V.obj) :
    ∃ z, V.mem z x ∧ ∀ n, V.mem n V.omega → (V.atPair z n V.one ↔ Command V V.omega L A T y n) := by
  obtain ⟨r,hr⟩ := V.relate V.omega V.two
    (push V.one (push V.omega (push L (push A (push T (V.env y))))))
    (fun a => a 1 = a 2 ↔ Command V (a 3) (a 4) (a 5) (a 6) (a 7) (a 0)) (by
      unfold Command Query Slot Panels Lit
      sets16410)
  obtain ⟨z,mz,ev⟩ := select hr (by
    intro n _
    by_cases yes : Command V V.omega L A T y n
    · exact ⟨V.one,(two_iff V.laws _).mpr (.inr rfl),iff_of_true rfl yes⟩
    exact ⟨V.empty,(two_iff V.laws _).mpr (.inl rfl),iff_of_false (one_ne V.laws).symm yes⟩)
  exact ⟨z,(sp _).mpr mz,fun n mn => (binary_value mz mn).symm.trans (ev _ mn)⟩

theorem program_map (sig : Sigma V.toSets p d) (alg : Algebra V V.omega x b)
    (mt : V.Map T V.omega d) (en : Enumerated V L) (A : V.obj) :
    ∃ u, Meas V.toSets p d x b u ∧ ∀ y, V.mem y p → ∀ n, V.mem n V.omega →
        (V.atPair (V.app u y) n V.one ↔ FormulaPass V L A n (Lit V T y)) := by
  obtain ⟨r,hr⟩ := V.relate p x (push V.omega (push V.one (push L (push A (V.env T)))))
    (fun a => ∀ n, V.mem n (a 2) → (V.atPair (a 1) n (a 3) ↔
      Command V (a 2) (a 4) (a 5) (a 6) (a 0) n)) (by
        unfold Command Query Slot Panels Lit
        sets16410)
  obtain ⟨u,mu,ev⟩ := select hr (fun y _ => run_commands alg.1 L A T y)
  refine ⟨u,basic_meas alg sig mu ?_,ev⟩
  rintro e ⟨s,v,fs,mv,cy⟩
  let rel : GroundRelation V := fun a n y => V.mem n (a 0) → (V.atPair (a 1) n (a 2) ↔
    Command V (a 3) (a 4) (a 5) (a 6) y n)
  have dr : InternallyCodedRelation V rel := by
    intro idx n y
    unfold rel Command Query Slot Panels Lit
    sets16410
  obtain ⟨E,mE,hE⟩ := obs_all sig (enumerate_nat V) dr
    (push s (push v (push V.one (push V.omega (push L (push A (V.env T))))))) (by
      intro n _
      apply obs_imp sig
      by_cases pos : V.atPair v n V.one
      · exact obs_congr (obs_formula sig mt en A n) fun _ _ => (iff_true_left pos).symm
      exact obs_congr (obs_not sig (obs_formula sig mt en A n)) fun _ _ => (iff_false_left pos).symm)
  refine ⟨E,mE,?_⟩
  intro y
  by_cases my : V.mem y p
  · have mx := (mu.2 _ my).1
    have path := (alg.1 _).mp mx
    rw [hE y my,cy,and_iff_right my,and_iff_right mx]
    constructor
    · intro test j mj
      have m := fs.1 j mj
      have iff : V.atPair v j V.one ↔ V.atPair (V.app u y) j V.one :=
        (test j m mj).trans (ev y my j m).symm
      rw [← binary_value mv mj,← binary_value path m] at iff
      rcases (two_iff V.laws _).mp (path.2 _ m).1 with h|h
      · rcases (two_iff V.laws _).mp (mv.2 _ mj).1 with f|f
        · exact h.trans f.symm
        exact (iff.mp f).trans f.symm
      exact h.trans (iff.mpr h).symm
    intro test j mj sj
    have eq : V.app (V.app u y) j = V.app v j := test _ sj
    exact (binary_value mv sj).symm.trans ((iff_of_eq (congrArg (· = V.one) eq.symm)).trans
      ((binary_value path mj).trans (ev y my _ mj)))
  exact iff_of_false (fun h => my (event_subset sig mE _ h)) (fun h => my h.1)

end
end IU11121.Spectra.FreshRows
