import IU11121RowsStopLoss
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

theorem Frozen.compose (fr : Frozen V J Z H x A D) (fs : Frozen V J Z L w A B)
    (sp : Space V J Z) (my : V.mem y Z)
    (hl : V.sub H L) (cl : Clamp V J H x y w) : Frozen V J Z L y D B := by
  intro t
  rw [fs]
  refine and_congr_right fun mt => ?_
  constructor
  · rintro ⟨z,mz,cz⟩
    obtain ⟨u,mu,cu⟩ := clamp sp my mt L
    refine ⟨u,(fr _).mpr ⟨mu,z,mz,?_⟩,cu⟩
    intro i mi
    refine ⟨fun m => ((cz _ mi).1 (hl _ m)).trans ((cl _ mi).1 m),?_⟩
    intro n
    by_cases m : V.mem i L
    · rw [(cz _ mi).1 m,(cl _ mi).2 n,(cu _ mi).1 m]
    rw [(cz _ mi).2 m,(cu _ mi).2 m]
  rintro ⟨u,mu,cu⟩
  obtain ⟨_,z,mz,cz⟩ := (fr _).mp mu
  refine ⟨z,mz,?_⟩
  intro i mi
  constructor
  · intro m
    by_cases n : V.mem i H
    · rw [(cz _ mi).1 n,(cl _ mi).1 n]
    rw [(cz _ mi).2 n,(cu _ mi).1 m,(cl _ mi).2 n]
  intro n
  rw [(cz _ mi).2 (fun m => n (hl _ m)),(cu _ mi).2 n]

theorem survivor_prefix (std : StandardApp V) (law : Data V J Z b c d μ)
    (pf : PrefixSet V I h) (th : Thresholds V I x y f g)
    (mi : V.mem i I) (gap : GapValue V f g i q r)
    (ma : V.mem A c) (sur : Survivors V J Z μ I h f g A E) (mw : V.mem w E)
    (fr : Frozen V J Z (V.app h i) w A D) (fs : Frozen V J Z (V.app h i) w E B)
    (mt : V.mem t D) (no : ¬ V.mem t B) :
    ∃ j, (V.mem j I ∧ V.mem i j) ∧ Alarm V J Z μ (V.app h j) t D q := by
  obtain ⟨m,clear⟩ := (sur _).mp mw
  have az := law.sub (law.field ma)
  have wz := az _ m
  obtain ⟨tz,z,mz,cl⟩ := (fr _).mp mt
  by_contra miss
  apply no
  refine (fs _).mpr ⟨tz,z,(sur _).mpr ⟨mz,?_⟩,cl⟩
  intro j a b mj v bad
  by_cases le : V.sub (V.app h j) (V.app h i)
  · obtain ⟨_,K,fin,ctl⟩ := (law.led.1 _).mp ma
    exact clear _ _ _ mj v ((alarm_eq std law.alg.1 az fin.1 ctl (az _ mz) wz
      (fun _ mk m => (cl _ (fin.1 _ mk)).1 (le _ m))).mp bad)
  have lt : V.mem i j := by
    rcases ord_compare (pf.1 _ mi) (pf.1 _ mj) with ji|ij
    · rcases ord_compare (pf.1 _ mj) (pf.1 _ mi) with ij|ji'
      · obtain rfl := sub_eq (V:=V) ji ij
        exact (le (fun _ a => a)).elim
      exact (le (pf.2 _ _ mj mi ji')).elim
    exact ij
  obtain ⟨W,frozen',no'⟩ := bad.raise law (az _ mz) ma (th.rates mj v).2.1 (th.lower mi mj lt gap v)
  exact miss ⟨j,⟨mj,lt⟩,W,fr.compose frozen' law.alg.1 tz (pf.2 _ _ mi mj lt) cl,no'⟩

end
end IU11121.Spectra.FreshRows
