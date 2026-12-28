import IU11121RowsStoppingGap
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

def NoAlarm (V : ZFCModel.{0}) (J Z μ I h f g A w : V.obj) :=
  ∀ i a b, V.mem i I → GapValue V f g i a b → ¬ Alarm V J Z μ (V.app h i) w A b

def Survivors (V : ZFCModel.{0}) (J Z μ I h f g A E : V.obj) :=
  ∀ w, V.mem w E ↔ V.mem w A ∧ NoAlarm V J Z μ I h f g A w

theorem noAlarmD (std : StandardApp V) (J Z μ I h f g A w : Nat) :
    V.D (fun s => NoAlarm V (s J) (s Z) (s μ) (s I) (s h) (s f) (s g) (s A) (s w)) := by
  unfold NoAlarm GapValue Alarm Frozen Clamp
  solveTree11121 std

theorem survivors (std : StandardApp V) (J Z μ I h f g A : V.obj) :
    ∃ E, Survivors V J Z μ I h f g A E := by
  exact V.cut A (push J (push Z (push μ (push I (push h (push f (push g (V.env A))))))))
    (fun z => NoAlarm V (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 0))
    (by apply noAlarmD std)

theorem Survivors.field (sur : Survivors V J Z μ I h f g A E)
    (std : StandardApp V) (law : Data V J Z b c d μ) (ma : V.mem A c) : V.mem E c := by
  obtain ⟨az,K,fin,ctl⟩ := (law.led.1 _).mp ma
  refine (law.led.1 _).mpr ⟨fun _ m => az _ ((sur _).mp m).1,K,fin,?_⟩
  intro x y mx my eq
  rw [sur,sur]
  have val (i) (mi : V.mem i K) : V.app x i = V.app y i :=
    map_at ((law.alg.1 _).mp mx) ((eq i _ mi).mpr (((law.alg.1 _).mp my).2 _ (fin.1 _ mi)).2)
  apply and_congr (ctl x y mx my eq)
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ =>
      not_congr (alarm_eq std law.alg.1 az fin.1 ctl mx my (H:=V.app h i) (fun _ m _ => val _ m))

theorem Survivors.mono (sur : Survivors V J Z μ I h f g A E)
    (sur' : Survivors V J Z μ I h f g B D)
    (std : StandardApp V) (law : Data V J Z b c d μ)
    (ma : V.mem A c) (mb : V.mem B c) (ab : V.sub A B) :
    V.sub E D := by
  intro w mw
  obtain ⟨m,clr⟩ := (sur _).mp mw
  have wz := law.sub (law.field ma) _ m
  refine (sur' _).mpr ⟨ab _ m,?_⟩
  rintro i l r mi gap ⟨T,ft,no⟩
  obtain ⟨S,fs⟩ := frozen std J Z (V.app h i) w A
  have le := law.mono (law.field (fs.field law wz ma)) (law.field (ft.field law wz mb)) (fs.mono ft ab)
  exact clr i l r mi gap ⟨S,fs,fun hit => no (le _ hit)⟩

end
end IU11121.Spectra.FreshRows
