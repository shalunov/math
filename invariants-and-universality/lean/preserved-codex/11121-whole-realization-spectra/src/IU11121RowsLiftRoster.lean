import IU11121RowsDescendLocal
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

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

theorem BaseChange.lift_roster (h : BaseChange V W ι) (std : StandardApp W)
    (law : Data V J X b c g μ) (law' : Data W (ι J) Z' b' c' g' μ')
    (ma : V.Map a V.omega c) (onto : V.Onto a V.omega c) :
    ∃ r, RosterLift W Z' c' (ι X) (ι a) r := by
  obtain ⟨R,hr⟩ := W.relate W.omega c' (push (ι X) (W.env (ι a)))
    (fun z => ∀ x, W.mem x (z 2) → (W.mem x (z 1) ↔ W.mem x (W.app (z 3) (z 0))))
    (by solveTree11121 std)
  obtain ⟨r,mr,ev⟩ := select hr (by
    intro i mi
    obtain ⟨n,mn,rfl⟩ := h.naturals mi
    obtain ⟨B,mb,e⟩ := h.up_local law.alg.1 law'.alg.1
      ((law.led.1 _).mp (ma.2 _ mn).1)
    refine ⟨B,(law'.led.1 _).mpr mb,?_⟩
    change ∀ x, W.mem x (ι X) → (W.mem x B ↔ W.mem x (W.app (ι a) (ι n)))
    intro x mx
    obtain ⟨x,mx₀,rfl⟩ := (h.members _ _).mp mx
    rw [h.app ma mn,h.mem]
    exact e _ mx₀)
  refine ⟨r,mr,?_,h.bit_space law.alg.1 law'.alg.1 (show V.sub X X from fun _ m => m),ev⟩
  intro A mA
  obtain ⟨B,mb,e⟩ := h.down_local law.alg.1 law'.alg.1 ((law'.led.1 _).mp mA)
  obtain ⟨n,mn,rfl⟩ := onto B ((law.led.1 _).mpr mb)
  have mn' := (h.nat _).mpr mn
  have tr (x) (mx : V.mem x X) : W.mem (ι x) (W.app r (ι n)) ↔ W.mem (ι x) A := by
    have eq : W.mem (ι x) (W.app r (ι n)) ↔ W.mem (ι x) (W.app (ι a) (ι n)) :=
      ev _ mn' _ ((h.mem _ _).mpr mx)
    rw [eq,h.app ma mn,h.mem,e _ mx]
  have f₁ := (law'.led.1 _).mp (mr.2 _ mn').1
  have f₂ := (law'.led.1 _).mp mA
  exact ⟨_,mn',W.laws.ext _ _ fun _ => ⟨h.local_imp law.alg.1 law'.alg.1 f₁ f₂
    (fun x m => (tr x m).mp) _,h.local_imp law.alg.1 law'.alg.1 f₂ f₁
    (fun x m => (tr x m).mpr) _⟩⟩

def AgreesField (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (X a : V.obj) (a' : W.obj) :=
  ∀ i, V.mem i V.omega → ∀ x, V.mem x X →
    (W.mem (ι x) (W.app a' (ι i)) ↔ V.mem x (V.app a i))

theorem RosterLift.agrees (rs : RosterLift W Z' c' (ι X) (ι a) a')
    (h : BaseChange V W ι) (ma : V.Map a V.omega c) : AgreesField V W ι X a a' := by
  intro i mi x mx
  rw [rs.2.2.2 _ ((h.nat _).mpr mi) _ ((h.mem _ _).mpr mx),h.app ma mi,h.mem]

end
end IU11121.Spectra.FreshRows
