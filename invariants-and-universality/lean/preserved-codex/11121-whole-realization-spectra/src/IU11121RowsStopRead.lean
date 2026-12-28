import IU11121RowsFirstAlarm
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {Z' b' c' g' μ' : W.obj}

theorem StopSwap.read (sw : StopSwap V J Z μ K I h A r a u v)
    (std : StandardApp V) (sp : Space V J Z) (az : V.sub A Z)
    (kj : V.sub K J) (ctl : Controls V Z A K) (pf : PrefixSet V I h)
    (ma : V.mem a X) (pr : V.Product T F X) (sf : Space V K F) (st : V.sub T F)
    (mu : V.mem u F) (mv : V.mem v F) (my : V.mem y Z) (uy : V.sub u y) :
    ∃ i, FirstAlarm V J Z μ I h y A r i ∧
      (∀ B D, Frozen V J Z (V.app h i) y A B → Table V K B D → V.mem v D) ∧
      ∃ s t, a = V.ordered s t ∧ V.mem s F ∧ V.mem t F ∧
        Clamp V K (V.app h i) u v s ∧ Clamp V K (V.app h i) v u t := by
  obtain ⟨s,t,x,i,rfl,mx,sx,first,cu,cv⟩ := sw
  obtain ⟨b,d,mb,md,e⟩ := (pr _).mp ma
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  have ms := st _ mb
  have eq := (graph_sub ((sf _).mp ms) ((sp _).mp (az _ mx)) kj).mp sx
  have val := (graph_sub ((sf _).mp mu) ((sp _).mp my) kj).mp uy
  have alarm := first.shift std sp az kj ctl (az _ mx) my pf (by
    intro k mk m
    rw [eq k mk,val k mk,(cu _ mk).1 m])
  refine ⟨i,alarm,?_,s,t,rfl,ms,md,cu.undo cv⟩
  intro B D fb td
  obtain ⟨w,mw,d⟩ := pad kj ((sf _).mp mv)
  have vw : V.sub v w := (graph_sub ((sf _).mp mv) mw kj).mpr (fun _ m => (d _ (kj _ m)).1 m)
  obtain ⟨z,mz,cz⟩ := clamp sp my ((sp _).mpr mw) (V.app h i)
  refine (td _).mpr ⟨(sf _).mp mv,w,(fb.read sp az ((sp _).mpr mw) mz cz).mpr ?_,vw⟩
  apply (control_apps sp kj ctl (az _ mx) mz ?_).mp mx
  intro k mk
  by_cases m : V.mem k (V.app h i)
  · rw [(cz _ (kj _ mk)).1 m,val k mk,(cu _ mk).1 m,eq k mk]
  rw [(cz _ (kj _ mk)).2 m,(d _ (kj _ mk)).1 mk,(cv _ mk).2 m,eq k mk]

end
end IU11121.Spectra.FreshRows
