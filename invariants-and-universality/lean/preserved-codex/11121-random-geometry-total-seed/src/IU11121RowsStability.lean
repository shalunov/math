import IU11121RowsHit
import IU11121RecursiveSchedule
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

theorem join_depth (hd : V.mem d V.omega) (he : V.mem e V.omega) :
    ∃ b, V.mem b V.omega ∧ V.sub d b ∧ V.sub e b := by
  rcases V.omega_ord.2.2 d e hd he with rfl|de|ed
  · exact ⟨_,hd,fun _ m => m,fun _ m => m⟩
  · exact ⟨_,he,V.omega_ord.2.1 _ he _ de,fun _ m => m⟩
  exact ⟨_,hd,fun _ m => m,V.omega_ord.2.1 _ hd _ ed⟩

def MonotoneTest (V : ZFCModel.{0}) (T : V.obj) :=
  ∀ n d b, V.mem n V.omega → V.mem d V.omega → V.mem b V.omega →
    V.sub d b → V.atPair T n d → V.atPair T n b

theorem bounded_tests (incr : MonotoneTest V T) (hb : V.mem b V.omega)
    (per : ∀ m, V.mem m b → V.atPair C n m → ∃ e, V.mem e V.omega ∧ V.atPair T m e) :
    ∃ d, V.mem d V.omega ∧ V.sub b d ∧ ∀ m, V.mem m b → V.atPair C n m → V.atPair T m d := by
  obtain ⟨H,hH⟩ := V.cut (V.power V.omega) (push C (push n (push T (push b (V.env V.omega)))))
    (fun z => ∃ d, V.mem d (z 5) ∧ V.sub (z 4) d ∧
      ∀ m, V.mem m (z 0) → V.mem m (z 4) → V.atPair (z 1) (z 2) m → V.atPair (z 3) m d)
    (by sets16410)
  have start : V.mem V.empty H := (hH _).mpr
    ⟨(V.laws.power_spec _ _).mpr (fun _ h => (V.laws.empty_spec _ h).elim),_,hb,
      fun _ h => h,fun _ h => (V.laws.empty_spec _ h).elim⟩
  have fin : FiniteSubset V.toSets b V.omega := ⟨V.omega_ord.1 _ hb,finite_num V hb⟩
  suffices V.mem b H by
    obtain ⟨_,d,md,sd,read⟩ := (hH _).mp this
    exact ⟨d,md,sd,fun m mm => read m mm mm⟩
  refine finite_induction H start ?_ fin
  intro s i fs mi _ ms
  obtain ⟨_,d,md,sd,read⟩ := (hH _).mp ms
  obtain ⟨e,me,val⟩ : ∃ e, V.mem e V.omega ∧ (V.mem i b → V.atPair C n i → V.atPair T i e) := by
    by_cases hit : V.mem i b ∧ V.atPair C n i
    · obtain ⟨e,me,t⟩ := per _ hit.1 hit.2
      exact ⟨e,me,fun _ _ => t⟩
    exact ⟨_,hb,fun h g => (hit ⟨h,g⟩).elim⟩
  obtain ⟨a,ma,da,ea⟩ := join_depth md me
  refine (hH _).mpr ⟨(V.laws.power_spec _ _).mpr (fun z h =>
    ((V.adjoin_iff _ _ _).mp h).elim (fs.1 z) (fun eq => eq.symm ▸ mi)),
    a,ma,fun z h => da z (sd z h),?_⟩
  intro z mz zb cz
  rcases (V.adjoin_iff _ _ _).mp mz with h|rfl
  · exact incr _ _ _ (fs.1 _ h) md ma da (read _ h zb cz)
  exact incr _ _ _ mi me ma ea (val zb cz)

theorem stabilize (rank : Ranked V C) (incr : MonotoneTest V T)
    (step : ∀ n, V.mem n V.omega →
      (∀ b, V.mem b V.omega → ∃ d, V.mem d V.omega ∧ V.sub b d ∧
         ∀ m, V.mem m b → V.atPair C n m → V.atPair T m d) →
      ∃ d, V.mem d V.omega ∧ V.atPair T n d) :
    ∀ n, V.mem n V.omega → ∃ d, V.mem d V.omega ∧ V.atPair T n d := by
  obtain ⟨H,hH⟩ := V.cut V.omega (push T (V.env V.omega)) (fun z =>
    ¬ ∃ d, V.mem d (z 2) ∧ V.atPair (z 1) (z 0) d) (by sets16410)
  intro i hi
  by_contra bad
  obtain ⟨n,hn,minimal⟩ := rank H (fun _ m => ((hH _).mp m).1) ⟨_,(hH _).mpr ⟨hi,bad⟩⟩
  obtain ⟨nw,no⟩ := (hH _).mp hn
  refine no (step _ nw (fun b hb => bounded_tests incr hb ?_))
  intro m mm e
  by_contra h
  exact minimal m e ((hH _).mpr ⟨V.omega_ord.1 _ hb _ mm,h⟩)

end
end IU11121.Spectra.FreshRows
