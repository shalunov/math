import IU11121RowsWindowWitness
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

def Shield (V : ZFCModel.{0}) (X J b : V.obj) (P : V.obj → Prop) :=
  ∃ A, V.sub A b ∧ V.AtMost A V.omega ∧ ∀ H, V.sub H X →
    (∀ a, V.mem a A → ClopenOn V J H a) → P H

theorem Shield.and (u : Shield V X J b P₀) (v : Shield V X J b Q₁) :
    Shield V X J b (fun H => P₀ H ∧ Q₁ H) := by
  obtain ⟨A,m,s,h⟩ := u
  obtain ⟨B,n,t,g⟩ := v
  obtain ⟨C,sub,sm,a,b⟩ := double_bound (V:=V) ⟨V.omega_card,.inl rfl⟩ m n s t
  exact ⟨C,sub,sm,fun H p k =>
    ⟨h H p fun _ e => k _ (a _ e),g H p fun _ e => k _ (b _ e)⟩⟩

theorem Shield.mono (u : Shield V X J b P₀)
    (v : ∀ H, V.sub H X → P₀ H → Q₁ H) : Shield V X J b Q₁ := by
  obtain ⟨A,m,s,h⟩ := u
  exact ⟨A,m,s,fun H p k => v H p (h H p k)⟩

theorem Shield.lusin (u : Shield V X J b P₀) (std : StandardApp V)
    (law : Data V J X b c g μ) (pos : IU11121.Positive V.toSets b μ S) :
    ∃ H, V.sub H S ∧ ProductClosed V X c H ∧ IU11121.Positive V.toSets b μ H ∧ P₀ H := by
  obtain ⟨A,m,s,h⟩ := u
  obtain ⟨H,sub,cl,ph,k⟩ := clopen_lusin std law s m pos
  exact ⟨H,sub,cl,ph,h H (law.sub ph.1) k⟩

theorem shield_map (sp : Space V J X) (mf : V.Map f I b) (sm : V.AtMost I V.omega) :
    Shield V X J b (fun H => ∀ i, V.mem i I → OnWindow V J H (fun z => V.mem z (V.app f i))) := by
  obtain ⟨A,d⟩ := V.cut b (push I (V.env f))
    (fun e => ∃ i, V.mem i (e 1) ∧ V.atPair (e 2) i (e 0)) (by sets16410)
  refine ⟨A,fun _ m => ((d _).mp m).1,image_small mf sm ?_,?_⟩
  · intro y m
    obtain ⟨_,i,k,r⟩ := (d y).mp m
    exact ⟨i,k,map_at mf r⟩
  intro H sub cl i m
  exact (cl _ ((d _).mpr ⟨(mf.2 _ m).1,i,m,(mf.2 _ m).2⟩)).window sp sub

theorem Question.shield (q : Question V X I Q₂) (sp : Space V J X)
    (sm : V.AtMost I V.omega) (events : ∀ i, V.mem i I → IU11122.Observed V X b (Q₂ i)) :
    Shield V X J b (fun H => ∀ i, V.mem i I → OnWindow V J H (Q₂ i)) := by
  obtain ⟨f,mf,e⟩ := q.event_map events
  exact (shield_map sp mf sm).mono fun _ sub w i m => (w i m).congr
    (fun _ k => e i m _ (sub _ k))

end
end IU11121.Spectra.FreshRows
