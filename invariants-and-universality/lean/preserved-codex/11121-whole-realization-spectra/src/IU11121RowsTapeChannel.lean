import IU11121RowsThinException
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

def TapeChannel (V : ZFCModel.{0}) (Y e ν X b μ p r f g : V.obj) :=
  Meas V.toSets Y e X b f ∧ Meas V.toSets X b Y e g ∧
    (∀ z, V.mem z Y → V.app g (V.app f z) = z ∧ V.app p (V.app f z) = V.app r z) ∧
    (∀ C, V.mem C b → V.app μ C = V.empty →
      ∃ A, V.mem A e ∧ V.app ν A = V.empty ∧ Pre V.toSets Y f C A)

theorem TapeChannel.transfer (ch : TapeChannel V Y e ν X b μ p r f g)
    (mt : Meas V.toSets Y e Y e t) (q : V.obj) (sa : V.sub A Y)
    (inj : V.InjOn r A) (nh : IU11122.NoNullHull V e ν A)
    (eq : ∀ z, V.mem z A → V.app F (V.app r z) = V.app t z) :
    ∃ B T, V.sub B X ∧
      (∀ w v, V.mem w B → V.mem v B → V.app p w = V.app p v → V.app q w = V.app q v) ∧
      IU11122.NoNullHull V b μ B ∧ Meas V.toSets X b Y e T ∧
      ∀ w, V.mem w B → V.app F (V.app p w) = V.app T w := by
  obtain ⟨T,mT,ev⟩ := IU11122.chain_meas ch.2.1 mt
  obtain ⟨B,m⟩ := V.cut X (push A (V.env f))
    (fun u => ∃ z, V.mem z (u 1) ∧ V.atPair (u 2) z (u 0)) (by sets16410)
  have read (w) : V.mem w B ↔ ∃ z, V.mem z A ∧ V.app f z = w := by
    refine (m w).trans ⟨?_,?_⟩
    · rintro ⟨_,z,mz,h⟩;exact ⟨z,mz,map_at ch.1.1 h⟩
    rintro ⟨z,mz,rfl⟩
    exact ⟨(ch.1.1.2 _ (sa _ mz)).1,z,mz,(ch.1.1.2 _ (sa _ mz)).2⟩
  refine ⟨B,T,fun _ a => ((m _).mp a).1,?_,?_,mT,?_⟩
  · intro w v mw mv h
    obtain ⟨x,mx,rfl⟩ := (read _).mp mw
    obtain ⟨y,my,rfl⟩ := (read _).mp mv
    rw [(ch.2.2.1 _ (sa _ mx)).2,(ch.2.2.1 _ (sa _ my)).2] at h
    rw [inj _ _ mx my h]
  · rintro ⟨C,mc,zc,sub⟩
    obtain ⟨U,mu,zu,pre⟩ := ch.2.2.2 _ mc zc
    exact nh ⟨U,mu,zu,fun z mz =>
      (pre _).mpr ⟨sa _ mz,sub _ ((read _).mpr ⟨z,mz,rfl⟩)⟩⟩
  intro w mw
  obtain ⟨z,mz,rfl⟩ := (read _).mp mw
  obtain ⟨a,b⟩ := ch.2.2.1 _ (sa _ mz)
  rw [ev _ ((m _).mp mw).1,a,b,eq _ mz]

end
end IU11121.Spectra.FreshRows
