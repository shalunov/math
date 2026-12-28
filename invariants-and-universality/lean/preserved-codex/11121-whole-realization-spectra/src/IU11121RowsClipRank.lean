import IU11121RowsProgram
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


theorem clipped_rank (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
    (bi : BorelI V.toSets i B) (unit : OpenUnit V (V.app g x) i) (mo : V.mem o i) :
    ∃ C, Meas V.toSets x b i B C ∧ ∀ y, V.mem y x → V.mem (V.app l y) i → V.app C y = V.app l y := by
  obtain ⟨S,mS,_,pr⟩ := rank_pull_full P rank unit
  obtain ⟨_,ml⟩ := rank.1
  obtain ⟨r,hr⟩ := V.relate x i (push S (push l (V.env o)))
    (fun a => (V.mem (a 0) (a 2) ∧ V.atPair (a 3) (a 0) (a 1)) ∨
      (¬ V.mem (a 0) (a 2) ∧ a 1 = a 4)) (by sets16410)
  obtain ⟨C,mC,val⟩ := select hr (by
    intro y my
    by_cases ms : V.mem y S
    · exact ⟨_,((pr _).mp ms).2,.inl ⟨ms,(ml.2 _ my).2⟩⟩
    exact ⟨o,mo,.inr ⟨ms,rfl⟩⟩)
  have onS (y) (my : V.mem y x) (s : V.mem y S) :
      V.app C y = V.app l y := (map_at ml ((val y my).resolve_right (fun d => d.1 s)).2).symm
  have offS (y) (my : V.mem y x) (s : ¬ V.mem y S) :
      V.app C y = o := ((val y my).resolve_left (fun d => s d.1)).2
  refine ⟨C,IU11122.measurable_generated bi.2 P.alg.2.1 mC ?_,
    fun y my m => onS y my ((pr _).mpr ⟨my,m⟩)⟩
  rintro a ⟨t,mt,ray⟩
  obtain ⟨e,me,_,re⟩ := rank_pull_ray P rank unit mt ray
  have notE (y) (my : V.mem y x) (s : ¬ V.mem y S) : ¬ V.mem y e :=
    fun m => s ((pr y).mpr ⟨my,((ray _).mp ((re y).mp m).2).1⟩)
  by_cases oa : V.mem o a
  · obtain ⟨d,df⟩ := difference V.laws x S
    obtain ⟨j,mj,un⟩ := event_cup P.alg me (P.diff P.alg.2.1.2.1 mS df)
    refine ⟨j,mj,?_⟩
    intro y
    by_cases my : V.mem y x
    · by_cases s : V.mem y S
      · rw [un,re,df,onS _ my s]
        tauto
      rw [un,df,offS _ my s]
      exact iff_of_true (.inr ⟨my,s⟩) ⟨my,oa⟩
    exact iff_of_false (fun m => my (P.sub mj _ m)) (fun m => my m.1)
  refine ⟨e,me,?_⟩
  intro y
  by_cases my : V.mem y x
  · by_cases s : V.mem y S
    · rw [re,onS _ my s]
    rw [offS _ my s]
    exact iff_of_false (notE y my s) (fun m => oa m.2)
  exact iff_of_false (fun m => my (P.sub me _ m)) (fun m => my m.1)

theorem path_equal (ma : V.Map a V.omega V.two) (md : V.Map d V.omega V.two)
    (same : ∀ n, V.mem n V.omega → (V.atPair a n V.one ↔ V.atPair d n V.one)) :
    a = d := by
  apply V.map_ext ma md
  intro i mi
  exact map_at ma ((binary_agree ma md mi (same i mi) _).mpr (md.2 _ mi).2)

theorem program_sampler (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
    (lb : Leb V.toSets i B μ) (unit : OpenUnit V (V.app g x) i)
    (sig : Sigma V.toSets p d) (mt : V.Map T V.omega d) (en : IU11122.Enumerated V L) (A : V.obj) :
    ∃ F, Meas V.toSets p d i B F ∧
    ∀ y z, V.mem y p → V.mem z x → V.mem (V.app l z) i →
      (∀ n, V.mem n V.omega → (V.atPair z n V.one ↔ FormulaPass V L A n (Lit V T y))) →
        V.app F y = V.app l z := by
  obtain ⟨o,mo⟩ := inhabited_of_ne (V := V) (interval_standard lb).1
  obtain ⟨C,mC,hC⟩ := clipped_rank P rank lb.1 unit mo
  obtain ⟨u,mu,eu⟩ := program_map sig P.alg mt en A
  obtain ⟨F,mF,ef⟩ := composite mu.1 mC.1
  refine ⟨F,⟨mF,?_⟩,?_⟩
  · intro a ma
    obtain ⟨v,mv,pre⟩ := mC.2 _ ma
    obtain ⟨e,me,q⟩ := mu.2 _ mv
    refine ⟨e,me,fun y => (q _).trans (and_congr_right fun my => ?_)⟩
    rw [pre,ef _ my,and_iff_right (mu.1.2 _ my).1]
  intro y z my mz hit read
  have eq := path_equal ((P.alg.1 _).mp (mu.1.2 _ my).1) ((P.alg.1 _).mp mz)
    (fun n mn => (eu y my n mn).trans (read n mn).symm)
  rw [ef _ my,eq,hC z mz hit]

end
end IU11121.Spectra.FreshRows
