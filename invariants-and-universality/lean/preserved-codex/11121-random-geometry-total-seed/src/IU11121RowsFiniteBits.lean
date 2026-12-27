import IU11121RowsCost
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


theorem reflect_map (R : RandomOver V W k) (m : W.Map (R.old f) (R.old a) (R.old b)) :
    V.Map f a b := by
  have val (z) (mz : V.mem z a) :
      W.app (R.old f) (R.old z) = R.old (V.app f z) ∧ V.mem (V.app f z) b ∧ V.atPair f z (V.app f z) := by
    obtain ⟨mb,mf⟩ := m.2 _ ((lift_mem R _ _).mpr mz)
    obtain ⟨y,my,eq⟩ := (R.membership _ _).mp mb
    rw [← eq,lift_edge] at mf
    have e := V.laws.application f z y mf (fun t mt =>
      R.inj _ _ ((map_at m ((lift_edge R _ _ _).mpr mt)).symm.trans eq.symm))
    rw [e]
    exact ⟨eq.symm,my,mf⟩
  refine ⟨?_,fun _ h => (val _ h).2⟩
  intro t ht
  obtain ⟨w,mw,e⟩ := m.1 _ ((lift_mem R _ _).mpr ht)
  obtain ⟨z,mz,rfl⟩ := (R.membership _ _).mp mw
  rw [(val z mz).1,← lift_ordered] at e
  exact ⟨z,mz,R.inj _ _ e⟩

theorem finite_old (R : RandomOver V W k) {t : W.obj}
    (fin : FiniteSubset W.toSets t (R.old a)) : ∃ u, R.old u = t := by
  suffices W.mem t (R.old (V.power a)) by
    obtain ⟨u,_,e⟩ := (R.membership _ _).mp this
    exact ⟨u,e⟩
  refine finite_induction _ ?_ ?_ fin
  · rw [← lift_empty R,lift_mem,V.laws.power_spec]
    exact fun _ h => (V.laws.empty_spec _ h).elim
  intro w z _ mz _ mw
  obtain ⟨u,hu,rfl⟩ := (R.membership _ _).mp mw
  obtain ⟨v,hv,rfl⟩ := (R.membership _ _).mp mz
  rw [← lift_adjoin,lift_mem,V.laws.power_spec]
  intro x h
  rcases (V.adjoin_iff _ _ _).mp h with mem|rfl
  · exact (V.laws.power_spec _ _).mp hu _ mem
  exact hv

theorem old_patterns (R : RandomOver V W k) (mn : V.mem n V.omega)
    (sp : Space V n d) : Space W (R.old n) (R.old d) := by
  intro t
  rw [← lift_two R]
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := (R.membership _ _).mp h
    exact (lift_map R ((sp _).mp hs)).1
  intro m
  obtain ⟨p,pr⟩ := V.cartesian n V.two
  have sub : W.sub t (R.old p) := by
    intro z mz
    obtain ⟨u,mu,rfl⟩ := m.1 _ mz
    exact (lift_set_product R pr _).mpr ⟨u,_,mu,(m.2 _ mu).1,rfl⟩
  have ft : V.mem V.two V.omega := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have fp := finite_prod (finite_num V mn) (finite_num V ft) pr
  have fw : FiniteSet W (R.old p) := by
    obtain ⟨a,ma,eq⟩ := fp
    exact ⟨_,(old_nat R _).mpr ma,old_equinum R eq⟩
  obtain ⟨u,rfl⟩ := finite_old R ⟨sub,fin_sub fw sub⟩
  exact (lift_mem R _ _).mpr ((sp _).mpr (reflect_map R m))

end
end IU11121.Spectra.FreshRows
