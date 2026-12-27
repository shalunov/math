import IU11121RowsRankSum
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem rank_point (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
    (ct : Cut V.toSets t) (ne : t ≠ V.empty) (sub : V.sub t (V.app g x)) :
    ∃ z, V.mem z x ∧ V.app l z = t := by
  obtain ⟨a,ma,e,read⟩ := rank_uniform P rank ct sub
  have ne' : a ≠ V.empty := fun h => ne (by rw [← e,h,P.empty])
  obtain ⟨z,mz,ap,top⟩ := lex_boundary P.alg.1 (P.sub ma) (inhabited_of_ne (V := V) ne') V.empty
  obtain ⟨u,mu,low,eq⟩ := rank.2 _ mz
  refine ⟨z,mz,sub_eq (V := V) ?_ ?_⟩
  · rw [eq]
    apply rank_upper P rank mu ct
    intro s ms
    obtain ⟨sx,n,mn,bef⟩ := (low _).mp ms
    obtain ⟨r,mr,cl⟩ := ap _ (V.laws.infinity.1.2 _ mn)
    exact join_sub (V := V) (rank_mono P rank sx (P.sub ma _ mr)
      ⟨_,mn,close_right bef cl⟩) (((read _).mp mr).2.1)
  rw [← e]
  apply rank_upper P rank ma (rank_cut P rank mz)
  intro r mr
  have rx := P.sub ma _ mr
  rcases lex_cases ((P.alg.1 _).mp rx) ((P.alg.1 _).mp mz) with rfl|le|lt
  · exact fun _ h => h
  · exact rank_mono P rank rx mz le
  exact ((top _ mr).1 rfl lt).elim

theorem reverse_cut (c1 : Cut V.toSets x) (c2 : Cut V.toSets y) :
    (¬ LT V.toSets x y) ↔ V.sub y x := by
  constructor
  · intro h
    rcases cut_total c1 c2 with lt|lt
    · obtain rfl : x = y := Classical.byContradiction (fun e => h ⟨lt,e⟩)
      exact fun _ m => m
    exact lt
  exact fun h lt => lt.2 (sub_eq (V := V) lt.1 h)

variable {x' b' c' f' g' l' T' U' : W.obj} {c₀ f₀ : V.obj}
variable (R : RandomOver V W k) (G : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V V.omega x b c f g) (ls : Lens V R.bits R.space V.omega x h p)
  (arr : ArrayBit R U') (bl : BlockRead R U' h T') (recT : Recurrent W T')
  (rank : Ranks V x b g l)
  (P' : Data W W.omega x' b' c' f' g') (rank' : Ranks W x' b' g' l')
include G P ls arr bl recT rank P' rank'

theorem upper_read (ct : Cut V.toSets t) (ne : t ≠ V.empty) (tx : V.sub t (V.app g x))
    (da : ∀ z, V.mem z a ↔ V.mem z x ∧ V.sub t (V.app l z)) :
    V.mem a b ∧ (ReadsEvent R V.omega h a ↔ W.sub (R.old t) (W.app l' T')) := by
  obtain ⟨r,mr,er⟩ := rank_point P rank ct ne tx
  obtain ⟨u,mu,eu,du⟩ := rank_uniform P rank ct tx
  have dif : Diff V.toSets x u a := by
    intro z
    rw [da,du]
    exact and_congr_right fun mz => by rw [and_iff_right mz,reverse_cut (rank_cut P rank mz) ct]
  obtain ⟨e,me,low,eq⟩ := rank.2 _ mr
  have sub : V.sub u e := by
    intro z m
    obtain ⟨mz,lt⟩ := (du _).mp m
    rw [← er] at lt
    exact (low _).mpr ⟨mz,rank_lex_of_lt P rank mz mr lt⟩
  have same := read_equimass R G P ls mu me sub (eu.trans (er.symm.trans eq))
  have mt := (P'.alg.1 _).mpr bl.1
  have mo := (P'.alg.1 _).mpr (lift_stream R ((P.alg.1 _).mp mr))
  refine ⟨P.diff P.alg.2.1.2.1 mu dif,?_⟩
  rw [read_negative P R G ls mu dif,same,read_lex R G P ls arr bl ((P.alg.1 _).mp mr) low,
    ← er,carry_rank R P P' rank rank' mr,← reverse_cut (rank_cut P' rank' mt) (rank_cut P' rank' mo)]
  exact not_congr ⟨fun lt => ⟨rank_mono P' rank' mt mo lt,rank_strict P' rank' recT mo lt⟩,
    rank_lex_of_lt P' rank' mt mo⟩

end
end IU11121.Spectra.FreshRows
