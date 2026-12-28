import IU11121RowsStreamSize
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

theorem power_omega_stream (sp : Space V V.omega Y) : V.AtMost (V.power V.omega) Y := by
  obtain ⟨r,h⟩ := V.relate (V.power V.omega) Y (push V.omega (V.env V.one))
    (fun e => ∀ i, V.mem i (e 2) → (V.mem i (e 0) ↔ V.atPair (e 1) i (e 3))) (by sets16410)
  refine disjoint_codes h ?_ ?_
  · intro A _
    obtain ⟨s,t⟩ := V.relate V.omega V.two (push A (V.env V.one))
      (fun e => V.mem (e 0) (e 2) ↔ e 1 = e 3) (by sets16410)
    obtain ⟨x,mx,ev⟩ := select t (by
      intro i _
      by_cases b : V.mem i A
      · exact ⟨V.one,(two_iff V.laws _).mpr (.inr rfl),iff_of_true b rfl⟩
      exact ⟨V.empty,(two_iff V.laws _).mpr (.inl rfl),iff_of_false b (one_ne V.laws).symm⟩)
    exact ⟨x,(sp _).mpr mx,fun i m => (ev _ m).trans
      ⟨fun e => e ▸ (mx.2 _ m).2,fun a => map_at mx a⟩⟩
  intro a b x ma mb _ l k
  apply V.laws.ext
  intro i
  by_cases m : V.mem i V.omega
  · exact (l _ m).trans (k _ m).symm
  exact iff_of_false (fun t => m ((V.laws.power_spec _ _).mp ma _ t))
    (fun t => m ((V.laws.power_spec _ _).mp mb _ t))

def OutsideCells (V : ZFCModel.{0}) (c S U : V.obj) :=
  ∀ a, V.mem a U ↔ V.mem a c ∧ ∀ z, V.mem z a → ¬ V.mem z S

theorem OutsideCells.read (d : OutsideCells V c S U) (cl : ProductClosed V Y c S) (m : V.mem z Y) :
    V.mem z S ↔ ¬∃ a, V.mem a U ∧ V.mem z a := by
  obtain ⟨O,⟨f,mf,_,un⟩,dif⟩ := cl
  refine ⟨fun a ⟨_,t,b⟩ => ((d _).mp t).2 _ b a,fun no => (dif _).mpr ⟨m,?_⟩⟩
  intro h
  obtain ⟨i,mi,t⟩ := (un _).mp h
  exact no ⟨_,(d _).mpr ⟨(mf.2 _ mi).1,fun _ a b =>
    ((dif _).mp b).2 ((un _).mpr ⟨_,mi,a⟩)⟩,t⟩

theorem compact_size (law : Data V V.omega Y b c f μ)
    (all : ∀ H, V.mem H A → ProductClosed V Y c H) :
    V.AtMost A Y := by
  obtain ⟨r,h⟩ := V.relate A (V.power c) (V.env c)
    (fun e => OutsideCells V (e 2) (e 0) (e 1)) (by unfold OutsideCells;sets16410)
  refine ZFCModel.trans (disjoint_codes h ?_ ?_) (ZFCModel.trans (power_mono
    (field_small law (V.refl_bound _))) (power_omega_stream law.alg.1))
  · intro H _
    obtain ⟨U,u⟩ := V.cut c (V.env H)
      (fun e => ∀ z, V.mem z (e 0) → ¬V.mem z (e 1)) (by sets16410)
    exact ⟨U,(V.laws.power_spec _ _).mpr (fun _ m => ((u _).mp m).1),u⟩
  intro H K U mh mk _ a b
  change OutsideCells V c H U at a
  change OutsideCells V c K U at b
  apply V.laws.ext
  intro z
  by_cases m : V.mem z Y
  · exact (a.read (all _ mh) m).trans (b.read (all _ mk) m).symm
  obtain ⟨_,_,d⟩ := all _ mh
  obtain ⟨_,_,e⟩ := all _ mk
  exact iff_of_false (fun t => m ((d _).mp t).1) (fun t => m ((e _).mp t).1)

end
end IU11121.Spectra.FreshRows
