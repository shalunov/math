import IU11121RowsSpiked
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


theorem pin_nondense (law : Law V i b μ p d ρ) (pg : PartialGraph V k i X Y s r)
    (geom : PlaneGeometry V k d ρ X Y) : ¬ ForGraphs V.toSets i b μ (DenseExtreme V.toSets) := by
  intro dense
  have pr := law.1.2.1
  have std := interval_standard law.1
  have some : ∃ z, V.mem z i := by
    by_contra no
    exact std.1 (V.laws.ext _ _ fun z => iff_of_false (fun m => no ⟨z,m⟩) (V.laws.empty_spec z))
  obtain ⟨z,mz⟩ := some
  obtain ⟨f,pin⟩ := pin_point pg mz
  have gn := pin_graph law pg geom pin
  have al := sigma_field pr.1
  have ms := singleton_event law.1.1 mz
  have md := inO al al.2.1 ms
  obtain ⟨t,ct,v⟩ := (plane_sides law).2 _ md
  have mt := law.2.1.2.2.1 _ ⟨_,_,al.2.1,md,ct⟩
  have pos : V.app ρ t ≠ V.empty := by
    have cn := probability_charge pr
    have eq := charge_part al cn al.2.1 ms (field_sub al ms)
    rw [(qty_zero cn.1 ms).mpr (law_atomless law _ mz),zero_add] at eq
    rw [v,← qty_val cn.1 md,eq,qty_val cn.1 al.2.1]
    exact probability_full pr
  have sub : V.sub (V.singleton t) d := fun x m => ((singleton_iff V.laws t x).mp m).symm ▸ mt
  obtain ⟨η,ex,near⟩ := dense _ _ _ _ _ std law.2.1 pin.1 _ gn _ _
    sub (fin_single V t) (gn.1.2.2.1 _ mt) pos
  have no := pin_extreme law pg geom pin ex mt (by
    intro x _ m
    exact ((onO _ _ _ _).mp ((prod_mem ct).mp m).2).2 ((singleton_iff V.laws z z).mpr rfl))
  obtain ⟨u,_,ad,_,lt,_⟩ := near t ((singleton_iff V.laws _ _).mpr rfl)
  rw [no] at ad
  rcases ad with h|h|h
  · exact lt.2 h.2
  · exact pos h.1
  exact h.1 rfl

theorem second_from_agreement (V : ZFCModel.{0}) [Countable V.obj]
    (agree : IU11122.RealAgreement V) :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧ Nonempty (RandomOver V W V.omegaOne) ∧
      ∃ i b l, Second W.toSets i b l := by
  obtain ⟨W,cW,R,_,_,_,i,b,l,_,_,_,_,_,pair,lb,all,sp,ex⟩ :=
    middle_spectrum_from_agreement V agree
  obtain ⟨_,_,pg⟩ := pair.2.2.1
  exact ⟨W,cW,⟨R⟩,i,b,l,lb,all,sp,ex,pin_nondense pair.1 pg pair.2.2.2.1⟩

end
end IU11121.Spectra.FreshRows
