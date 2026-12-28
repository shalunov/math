import IU11121RowsEventSize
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


theorem algebra_bound (alg : Algebra V j x b) (ne : ∃ z, V.mem z j)
    (cw : V.InfiniteCard w) (ck : V.InfiniteCard k)
    (pw : V.Equinum (V.power V.omega) w) (pk : V.Equinum (V.power w) k)
    (sm : V.AtMost j k) : V.AtMost b k := by
  obtain ⟨z,mz⟩ := ne
  obtain ⟨T,ht⟩ := V.cut (V.power j) (V.env V.omega)
    (fun a => V.AtMost (a 0) (a 1) ∧ ∃ i, V.mem i (a 0)) (by sets16410)
  have all (s) (ms : V.mem s T) : V.sub s j ∧ V.AtMost s V.omega ∧ ∃ i, V.mem i s :=
    ⟨(V.laws.power_spec _ _).mp ((ht _).mp ms).1,((ht _).mp ms).2⟩
  have st := support_family cw pk sm T all
  obtain ⟨r,hr⟩ := V.relate T b (V.env x)
    (fun a => Controls V (a 2) (a 1) (a 0)) (dControls V 5 1 0)
  apply cover_bound (r := r) ck st
  · intro a ma
    obtain ⟨s,sj,small,ctl⟩ := ((factor_iff alg).mp (factor_event alg ma)).2
    have mt : V.mem (V.adjoin s z) T := by
      refine (ht _).mpr ⟨(V.laws.power_spec _ _).mpr ?_,add_small small z,z,
        (V.adjoin_iff _ _ _).mpr (.inr rfl)⟩
      intro i hi
      rcases (V.adjoin_iff _ _ _).mp hi with h|rfl
      · exact sj _ h
      exact mz
    exact ⟨_,mt,(hr.2 _ _ mt ma).mpr (fun r t m n h =>
      ctl r t m n (fun i y hi => h i y ((V.adjoin_iff _ _ _).mpr (.inl hi))))⟩
  intro s ms B eq
  obtain ⟨sj,small,_⟩ := all s ms
  refine ZFCModel.trans (supported_size alg sj small ?_)
    (ZFCModel.trans (power_mono (small_of_equinum pw)) (small_of_equinum pk))
  intro a ma
  obtain ⟨m,h⟩ := (eq _).mp ma
  exact ⟨m,(hr.2 _ _ ms m).mp h⟩

theorem gch_powers (gch : V.GCH) :
    V.Equinum (V.power V.omega) V.omegaOne ∧ V.Equinum (V.power V.omegaOne) V.omegaTwo := by
  obtain ⟨a,na,ea⟩ := gch _ ⟨V.omega_card,.inl rfl⟩
  obtain ⟨t,nt,et⟩ := gch _ ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
  exact ⟨same_next na V.laws.omegaOne_spec ▸ ea,same_next nt V.laws.omegaTwo_spec ▸ et⟩

theorem second_infinite (V : ZFCModel.{0}) : V.InfiniteCard V.omegaTwo :=
  ⟨V.laws.omegaTwo_spec.1,.inr (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _
    V.laws.omegaOne_spec.2.1)⟩

theorem fair_size (old : Construction V V.omegaTwo j x b c f g) (gch : V.GCH) :
    V.AtMost b V.omegaTwo := by
  have cw : V.InfiniteCard V.omegaOne := ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
  have ck := second_infinite V
  obtain ⟨pw,pk⟩ := gch_powers gch
  apply algebra_bound old.2.1 _ cw ck pw pk (prod_size ck old.1 (V.refl_bound _) (small_omega ck))
  exact ⟨_,(prod_mem old.1).mpr ⟨V.laws.omegaTwo_spec.2.1,V.laws.infinity.1.1⟩⟩

end
end IU11121.Spectra.FreshRows
