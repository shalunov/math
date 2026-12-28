import IU11121RowsSurvivors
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

theorem stop_loss (std : StandardApp V) (law : Data V J Z b c d μ)
    (pf : PrefixSet V I h) (pa : PosRat V.toSets q) (pb : PosRat V.toSets r)
    (ab : RatLT V.toSets q r) :
    ∃ z, IU11121.Cut V.toSets z ∧ z ≠ V.empty ∧
      ∀ A E, V.mem A c → V.mem E c → V.sub E A → V.mem r (V.app μ A) →
        (∀ w, V.mem w A → ¬ V.mem w E →
          ∃ i, V.mem i I ∧ Alarm V J Z μ (V.app h i) w A q) → V.sub z (V.app μ E) := by
  obtain ⟨z,cz,nz,bd⟩ := stopping_gap pa pb ab
  refine ⟨z,cz,nz,?_⟩
  intro A E ma me sub hi hits
  obtain ⟨D,df⟩ := difference V.laws A E
  have md := (law.led.1 _).mpr (local_diff ((law.led.1 _).mp ma) ((law.led.1 _).mp me) df)
  have loss := stopping_bound std law ma md (fun _ m => ((df _).mp m).1) pf pa
    (fun _ m => hits _ ((df _).mp m).1 ((df _).mp m).2)
  have eq := law.additive (law.field md) (law.field me)
    (fun w m n => ((df _).mp m).2 n) (t:=A) (by
      intro w
      rw [df]
      exact ⟨fun m => or_iff_not_imp_right.mpr fun n => ⟨m,n⟩,
        fun e => e.elim And.left (sub _)⟩)
  exact bd _ _ _ (law.cut (law.field md)) (law.cut (law.field me))
    (law.cut (law.field ma)) eq loss hi

theorem Alarm.raise (a : Alarm V J Z μ H w A q) (law : Data V J Z b c d μ)
    (mw : V.mem w Z) (ma : V.mem A c) (pq : PosRat V.toSets q)
    (lt : RatLT V.toSets q r) : Alarm V J Z μ H w A r := by
  obtain ⟨B,fr,no⟩ := a
  exact ⟨B,fr,fun m => no ((law.cut (law.field (fr.field law mw ma))).2.2 _ _ pq m lt)⟩

theorem survivor_root (std : StandardApp V) (law : Data V J Z b c d μ)
    (pf : PrefixSet V I h) (th : Thresholds V I x y f g)
    (py : PosRat V.toSets y) (pt : PosRat V.toSets t) (lt : RatLT V.toSets y t) :
    ∃ z, IU11121.Cut V.toSets z ∧ z ≠ V.empty ∧
      ∀ A E, V.mem A c → Survivors V J Z μ I h f g A E → V.mem t (V.app μ A) → V.sub z (V.app μ E) := by
  obtain ⟨z,cz,nz,bd⟩ := stop_loss std law pf py pt lt
  refine ⟨z,cz,nz,?_⟩
  intro A E ma sur hi
  apply bd _ _ ma (sur.field std law ma) (fun _ m => ((sur _).mp m).1) hi
  intro w mw no
  by_contra miss
  apply no
  refine (sur _).mpr ⟨mw,?_⟩
  intro i q r mi gap a
  have p := th.rates mi gap
  exact miss ⟨i,mi,a.raise law (law.sub (law.field ma) _ mw) ma p.2.1 p.2.2.2.2⟩

end
end IU11121.Spectra.FreshRows
