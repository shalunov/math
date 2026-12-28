import IU11121RowsSlalom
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

theorem Slalom.cover (h : Slalom V K S) :
    ∃ A, V.sub A K ∧ V.AtMost A V.omega ∧
      ∀ y, V.mem y A ↔ ∃ n, V.mem n V.omega ∧ V.mem y (V.app S n) := by
  obtain ⟨A,rd⟩ := V.cut K (push V.omega (V.env S))
    (fun z => ∃ n F, V.mem n (z 1) ∧ V.atPair (z 2) n F ∧ V.mem (z 0) F) (by sets16410)
  have sub : V.sub A K := fun _ m => ((rd _).mp m).1
  have mem (y) : V.mem y A ↔ ∃ n, V.mem n V.omega ∧ V.mem y (V.app S n) := by
    constructor
    · intro my
      obtain ⟨n,F,mn,k,hit⟩ := ((rd _).mp my).2
      obtain rfl := map_at h.1 k
      exact ⟨n,mn,hit⟩
    rintro ⟨n,mn,hit⟩
    obtain ⟨mn',k⟩ := h.1.2 n mn
    exact (rd _).mpr ⟨(V.laws.power_spec _ _).mp mn' _ hit,n,_,mn,k,hit⟩
  refine ⟨A,sub,?_,mem⟩
  obtain ⟨r,rr⟩ := V.relate V.omega A (V.env S)
    (fun z => ∃ F, V.atPair (z 2) (z 0) F ∧ V.mem (z 1) F) (by sets16410)
  apply cover_bound (r:=r) ⟨V.omega_card,.inl rfl⟩ (V.refl_bound _)
  · intro y my
    obtain ⟨n,mn,t⟩ := (mem _).mp my
    exact ⟨n,mn,(rr.2 _ _ mn my).mpr ⟨_,(h.1.2 _ mn).2,t⟩⟩
  intro n mn B mb
  have sub' : V.sub B (V.app S n) := by
    intro y my
    obtain ⟨a,b⟩ := (mb _).mp my
    obtain ⟨F,k,m⟩ := (rr.2 _ _ mn a).mp b
    obtain rfl := map_at h.1 k
    exact m
  obtain ⟨k,mk,eq⟩ := finite_of_bound (sub_bound sub') (h.2 _ mn)
  exact ZFCModel.trans (small_of_equinum eq) (sub_bound (V.omega_ord.1 _ mk))

theorem Slalom.bounded (h : Slalom V V.omega S) :
    ∃ f, V.Map f V.omega V.omega ∧ ∀ n, V.mem n V.omega → V.sub (V.app S n) (V.app f n) := by
  obtain ⟨R,rr⟩ := V.relate V.omega V.omega (V.env S)
    (fun z => ∃ F, V.atPair (z 2) (z 0) F ∧ V.sub F (z 1)) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select rr (by
    intro n mn
    obtain ⟨mk,k⟩ := h.1.2 _ mn
    obtain ⟨a,b⟩ := finite_omega_bound (S:=V.app S n)
      ⟨(V.laws.power_spec _ _).mp mk,h.2 _ mn⟩
    exact ⟨_,a.num,_,k,b⟩)
  refine ⟨f,mf,?_⟩
  intro n mn
  obtain ⟨F,t,b⟩ := ev _ mn
  obtain rfl := map_at h.1 t
  exact b

end
end IU11121.Spectra.FreshRows
