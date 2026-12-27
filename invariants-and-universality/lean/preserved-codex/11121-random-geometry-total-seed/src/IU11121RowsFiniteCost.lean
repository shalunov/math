import IU11121RowsSplitCost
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

variable {A' B' μ' S' E' : W.obj}

theorem finite_cost (pr : Probability V.toSets S b μ) (pr' : Probability W.toSets S' B' μ')
    (mA : V.Map A V.omega b) (mA' : W.Map A' W.omega B') 
    (law : ∀ j, V.mem j V.omega → R.old (V.app μ (V.app A j)) = W.app μ' (W.app A' (R.old j)))
    (nested' : Separated R A A')
    (fin : FiniteSubset V.toSets u V.omega) (cup : Cup V u A a)
    (me : W.mem E' B') (cover : ∀ j, V.mem j u → W.sub (W.app A' (R.old j)) E') :
    W.sub (R.old (V.app μ a)) (W.app μ' E') := by
  obtain ⟨L,list,_⟩ := lists V
  obtain ⟨H,hH⟩ := W.cut (R.old L)
    (push (R.old A) (push (R.old μ) (push A' (push B' (push μ' (W.env (R.old L)))))))
    (fun z => RawFits W (z 1) (z 2) (z 0) (z 3) (z 4) (z 5) (z 6))
    (by unfold RawFits Cup;sets16410)
  have read (s) (fs : FiniteSubset V.toSets s V.omega) :
      W.mem (R.old s) H ↔ Fits R A μ s A' B' μ' :=
    (hH _).trans ((and_iff_right ((lift_mem R _ _).mpr ((list _).mpr fs))).trans
      (raw_fits_iff pr pr' mA mA' list fs))
  suffices W.mem (R.old u) H from (read _ fin).mp this u (fun _ h => h) a cup E' me cover
  refine finite_induction H ?_ ?_ (lift_finite R fin)
  · rw [← lift_empty R]
    apply (read _ (finite_zero V V.omega)).mpr
    intro s sub e ce _ _ _
    obtain rfl := empty_bound sub
    have emp : e = V.empty := empty_bound (fun _ m => by
      obtain ⟨_,_,h,_⟩ := (ce _).mp m
      exact (V.laws.empty_spec _ h).elim)
    rw [emp,pr.2.2.2.1,lift_empty]
    exact fun _ m => (W.laws.empty_spec _ m).elim
  intro t i ft mi _ mt
  obtain ⟨s,ms,rfl⟩ := (R.membership _ _).mp (((list.lift R) _).mpr ft)
  obtain ⟨j,mj,rfl⟩ := nat_old R mi
  have fs := (list _).mp ms
  rw [← lift_adjoin R]
  exact (read _ ((list _).mp (list.adjoin ms mj))).mpr
    (split_cost pr pr' mA mA' law nested' fs.1 mj ((read _ fs).mp mt))

end
end IU11121.Spectra.FreshRows
