import IU11121RowsFrozenTail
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

theorem survivor_bound (std : StandardApp V) (law : Data V J Z b c d μ)
    (pf : PrefixSet V I h) (th : Thresholds V I x y f g) (mi : V.mem i I) :
    ∃ z, IU11121.Cut V.toSets z ∧ z ≠ V.empty ∧
      ∀ A E w B, V.mem A c → Survivors V J Z μ I h f g A E → V.mem w E →
        Frozen V J Z (V.app h i) w E B → V.sub z (V.app μ B) := by
  obtain ⟨q,r,gap,pa,pb,_,lt,_⟩ := th.value mi
  obtain ⟨U,rd⟩ := V.cut I (V.env i) (fun z => V.mem (z 1) (z 0)) (by sets16410)
  change ∀ j, V.mem j U ↔ V.mem j I ∧ V.mem i j at rd
  have p : PrefixSet V U h := ⟨fun _ m => pf.1 _ ((rd _).mp m).1,
    fun _ _ l m => pf.2 _ _ ((rd _).mp l).1 ((rd _).mp m).1⟩
  obtain ⟨z,cz,nz,bd⟩ := stop_loss std law p pa pb lt
  refine ⟨z,cz,nz,?_⟩
  intro A E w B ma sur mw fr
  obtain ⟨aw,clear⟩ := (sur w).mp mw
  have wz := law.sub (law.field ma) _ aw
  obtain ⟨D,fd⟩ := frozen std J Z (V.app h i) w A
  have hit : V.mem r (V.app μ D) := Classical.byContradiction fun n => clear i q r mi gap ⟨D,fd,n⟩
  apply bd D B (fd.field law wz ma) (fr.field law wz (sur.field std law ma))
    (fr.mono fd (fun _ m => ((sur _).mp m).1)) hit
  intro t mt no
  obtain ⟨j,mj,bad⟩ := survivor_prefix std law pf th mi gap ma sur mw fd fr mt no
  exact ⟨j,(rd _).mpr mj,bad⟩

def SectionsBounded (V : ZFCModel.{0}) (J Z c μ H S : V.obj) :=
  ∃ z, IU11121.Cut V.toSets z ∧ z ≠ V.empty ∧
    ∀ w U B, V.mem w S → V.mem U c → V.sub S U →
      Frozen V J Z H w U B → V.sub z (V.app μ B)

end
end IU11121.Spectra.FreshRows
