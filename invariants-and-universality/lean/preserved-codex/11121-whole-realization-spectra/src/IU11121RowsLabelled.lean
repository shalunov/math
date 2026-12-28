import IU11121RowsFiniteReading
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

structure Labelled (P : Presentation O) (K p τ q B L : V.obj) : Prop where
  read : FiniteReading P K p τ q B
  codes : ∃ T, V.Map L V.omega T
  runs : ∀ n, V.mem n V.omega → V.Map (V.app L n) (V.app B n) K
  labels : ∀ n, V.mem n V.omega → ∀ w, V.mem w (V.app B n) →
    Possible V P.carrier P.edges p τ n (V.app (V.app L n) w) w

theorem FiniteReading.labelled (rd : FiniteReading P K p τ q B) :
    ∃ L, Labelled P K p τ q B L := by
  obtain ⟨C,hC⟩ := V.cartesian P.carrier K
  let e := push B (push K (push P.carrier (push P.edges (push p (V.env τ)))))
  obtain ⟨R,rr⟩ := V.relate V.omega (V.power C) e
    (fun z => ∃ F, V.atPair (z 2) (z 0) F ∧ V.Map (z 1) F (z 3) ∧
      ∀ w y, V.atPair (z 1) w y → Possible V (z 4) (z 5) (z 6) (z 7) (z 0) y w)
    (by repeat' first | apply dPossible | apply D.graph | apply D.atPair | apply D.imp |
          apply D.every | apply D.some | apply D.both)
  obtain ⟨L,ml,h⟩ := select rr (by
    intro n mn
    obtain ⟨T,tr⟩ := V.relate (V.app B n) K (push P.carrier
      (push P.edges (push p (push τ (V.env n)))))
      (fun z => Possible V (z 2) (z 3) (z 4) (z 5) (z 6) (z 1) (z 0))
      (by apply dPossible)
    obtain ⟨l,m,ev⟩ := select tr (rd.labels n mn)
    refine ⟨l,(V.laws.power_spec _ _).mpr ?_,_,(rd.rows.2 _ mn).2,m,?_⟩
    · intro z mz
      obtain ⟨x,mx,hx⟩ := m.1 _ mz
      exact (hC _).mpr ⟨_,_,(V.laws.power_spec _ _).mp (rd.rows.2 _ mn).1 _ mx,(m.2 _ mx).1,hx⟩
    intro w y wy
    have mw := (pair_domain m wy).1
    obtain rfl := map_at m wy
    exact ev _ mw)
  have all (n) (mn : V.mem n V.omega) :
      V.Map (V.app L n) (V.app B n) K ∧ ∀ w, V.mem w (V.app B n) →
        Possible V P.carrier P.edges p τ n (V.app (V.app L n) w) w := by
    obtain ⟨F,k,m,u⟩ := h n mn
    obtain rfl := map_at rd.rows k
    exact ⟨m,fun _ mw => u _ _ (m.2 _ mw).2⟩
  exact ⟨L,rd,⟨_,ml⟩,fun _ mn => (all _ mn).1,fun _ mn => (all _ mn).2⟩

end
end IU11121.Spectra.FreshRows
