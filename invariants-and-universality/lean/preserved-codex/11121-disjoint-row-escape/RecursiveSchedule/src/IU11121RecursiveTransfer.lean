import IU11121RecursiveEvaluator
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}

def Identical {V W W' : ZFCModel.{0}} {k l : V.obj}
    (R : RandomOver V W k) (S : RandomOver V W' l) (Q U : V.obj)
    (A B C : W.obj) (A' B' C' : W'.obj) :=
  Matches R S U A A' ∧ Matches R S U B B' ∧ Matches R S Q C C'

theorem old_nat (R : RandomOver V W k) (m : V.obj) :
    W.mem (R.old m) W.omega ↔ V.mem m V.omega := by
  rw [← lift_omega R,lift_mem]

theorem nat_old (R : RandomOver V W k) {w : W.obj} (h : W.mem w W.omega) :
    ∃ m, V.mem m V.omega ∧ R.old m = w := by
  rw [← lift_omega R] at h
  exact (R.membership _ _).mp h

theorem transfer_below (cube : ProdSet V.toSets V.omega Q U)
    (m : Matches R R' U A₁ A₂) (mx : Matches R R' Q x₁ x₂)
    (h : Below W A₁ (R.old n) x₁) : Below W' A₂ (R'.old n) x₂ := by
  obtain ⟨q,edge,miss⟩ := h
  obtain ⟨_,v,_,_,_,rfl⟩ := components R cube m.1 edge
  exact ⟨_,(m.edge n v).mp edge,mt (mx.2.2 _).mpr miss⟩

theorem transfer_truth (sq : ProdSet V.toSets V.omega V.omega Q)
    (cube : ProdSet V.toSets V.omega Q U)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (mx : Matches R R' Q x₁ x₂) (my : Matches R R' Q y₁ y₂)
    (mv : Matches R R' V.omega v₁ v₂)
    (hv : Truth W A₁ B₁ C₁ x₁ y₁ v₁) : Truth W' A₂ B₂ C₂ x₂ y₂ v₂ := by
  refine ⟨by rw [← lift_omega R']; exact mv.2.1,?_⟩
  intro m hm
  obtain ⟨n,hn,rfl⟩ := nat_old R' hm
  rw [← mv.2.2,hv.2 _ ((old_nat R _).mpr hn)]
  exact not_congr (or_congr ⟨transfer_below cube eq.1 mx,transfer_below cube eq.1.symm mx.symm⟩
    (or_congr ⟨transfer_below cube eq.2.1 my,transfer_below cube eq.2.1.symm my.symm⟩
      ⟨Matches.ex_child sq eq.2.2 mv _,Matches.ex_child sq eq.2.2.symm mv.symm _⟩))

theorem transfer_rays (cube : ProdSet V.toSets V.omega Q U)
    (ma : Matches R R' U A₁ A₂)
    (int : Interval W.toSets i₁) (int' : Interval W'.toSets i₂)
    (ra : Rays W i₁ A₁) : Rays W' i₂ A₂ := by
  intro m hm
  obtain ⟨n,hn,rfl⟩ := nat_old R' hm
  obtain ⟨t,h,row⟩ := ra _ ((old_nat R n).mpr hn)
  obtain ⟨u,hu⟩ := W'.cut (R'.old Q) (push A₂ (W'.env (R'.old n)))
    (fun z => W'.atPair (z 1) (z 2) (z 0)) (by sets16410)
  have r : Row W' A₂ (R'.old n) u := by
    intro q
    refine ⟨fun e => (hu _).mpr ⟨?_,e⟩,fun l => ((hu _).mp l).2⟩
    obtain ⟨_,v,_,hv,_,rfl⟩ := components R' cube ma.2.1 e
    exact (lift_mem R' _ _).mpr hv
  have mt : Matches R R' Q t u := by
    refine ⟨?_,fun _ m => ((hu _).mp m).1,fun q =>
      (row _).symm.trans ((ma.edge _ _).trans (r _))⟩
    intro z m
    obtain ⟨_,v,_,hv,_,rfl⟩ := components R cube ma.1 ((row _).mpr m)
    exact (lift_mem R _ _).mpr hv
  refine ⟨u,?_,r⟩
  rcases h with rfl|h
  · left
    apply W'.laws.ext
    intro z
    exact iff_of_false (fun m => by
      obtain ⟨_,_,v⟩ := mt.symm.move m
      exact W.laws.empty_spec _ v) (W'.laws.empty_spec _)
  exact .inr (mt.inside int int' h)

end
end IU11121.Spectra.Recursive
