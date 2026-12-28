import IU11121RowsStopRead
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

theorem stop_table (std : StandardApp V) (sf : Space V K F) (pr : V.Product T F X)
    (ta : Table V K E T) (ea : V.sub E A)
    (ex : ∀ x, V.mem x E → ∃ i, V.mem i I ∧ Alarm V J Z μ (V.app h i) x A r) :
    ∃ f, V.Map f X F ∧ ∀ a, V.mem a X → ∃ v, V.mem v F ∧
      StopSwap V J Z μ K I h A r a (V.app f a) v := by
  obtain ⟨R,rr⟩ := V.relate X F
    (push F (push J (push Z (push μ (push K (push I (push h (push A (V.env r)))))))))
    (fun z => ∃ v, V.mem v (z 2) ∧
      StopSwap V (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 0) (z 1) v)
    (by repeat' first | apply stopSwapD std | apply D.some | apply D.both | apply D.atom)
  apply select rr
  intro a ma
  obtain ⟨s,t,ms,mt,rfl⟩ := (pr _).mp ma
  obtain ⟨m,x,mx,sx⟩ := (ta _).mp ms
  obtain ⟨i,first⟩ := first_alarm std (ex _ mx)
  obtain ⟨u,mu,cu⟩ := clamp sf ((sf _).mpr m) mt (V.app h i)
  obtain ⟨v,mv,cv⟩ := clamp sf mt ((sf _).mpr m) (V.app h i)
  exact ⟨u,mu,v,mv,s,t,x,i,rfl,ea _ mx,sx,first,cu,cv⟩

theorem stop_injection (std : StandardApp V) (sp : Space V J Z) (az : V.sub A Z)
    (kj : V.sub K J) (ctl : Controls V Z A K) (pf : PrefixSet V I h)
    (pr : V.Product T F X) (sf : Space V K F) (st : V.sub T F)
    (mu : V.mem u F) (my : V.mem y Z) (uy : V.sub u y) (first : FirstAlarm V J Z μ I h y A r i)
    (frozenA : Frozen V J Z (V.app h i) y A B) (td : Table V K B D)
    (sx : V.sub S X) (sw : ∀ a, V.mem a S → ∃ v, V.mem v F ∧ StopSwap V J Z μ K I h A r a u v) :
    V.AtMost S D := by
  obtain ⟨R,rr⟩ := V.relate S F
    (push J (push Z (push μ (push K (push I (push h (push A (push r (V.env u)))))))))
    (fun z => StopSwap V (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 0) (z 10) (z 1))
    (by apply stopSwapD std)
  obtain ⟨f,mf,ev⟩ := select rr sw
  have recover (a) (ma : V.mem a S) :
      V.mem (V.app f a) D ∧ ∃ s t, a = V.ordered s t ∧ V.mem s F ∧ V.mem t F ∧
        Clamp V K (V.app h i) u (V.app f a) s ∧ Clamp V K (V.app h i) (V.app f a) u t := by
    have m : StopSwap V J Z μ K I h A r a u (V.app f a) := ev _ ma
    obtain ⟨j,z,t,rest⟩ := m.read std sp az kj ctl pf (sx _ ma) pr sf st mu (mf.2 _ ma).1 my uy
    obtain rfl := first.unique z pf
    exact ⟨t _ _ frozenA td,rest⟩
  refine ⟨f,⟨mf.1,fun _ m => ⟨(recover _ m).1,(mf.2 _ m).2⟩⟩,?_⟩
  intro a b ma mb eq
  obtain ⟨s,t,e,ms,mt,cs,ct⟩ := (recover _ ma).2
  obtain ⟨x,w,d,mx,mw,cx,cw⟩ := (recover _ mb).2
  rw [eq] at cs ct
  rw [e,d,cs.unique cx sf ms mx,ct.unique cw sf mt mw]

end
end IU11121.Spectra.FreshRows
