import IU11121RowsListMeasure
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

def OutputList (V : ZFCModel.{0}) (a t z y : V.obj) :=
  ∀ n, V.mem n V.omega → (V.atPair y n V.one ↔ V.mem z (V.app a (V.app t n)))

theorem output_predictor (std : StandardApp V) (law : Data V V.omega Y b c g μ)
    (ma : V.Map a V.omega c) (mt : V.Map t V.omega V.omega) :
    ∃ T, Meas V.toSets Y b Y b T ∧ ∀ z, V.mem z Y → OutputList V a t z (V.app T z) := by
  obtain ⟨R,hr⟩ := V.relate Y Y (push a (V.env t))
    (fun v => OutputList V (v 2) (v 3) (v 0) (v 1)) (by unfold OutputList;solveTree11121 std)
  obtain ⟨T,mT,ev⟩ := select hr (by
    intro z _
    obtain ⟨r,rr⟩ := V.relate V.omega V.two (push a (push t (V.env z)))
      (fun v => v 1 = V.one ↔ V.mem (v 4) (V.app (v 2) (V.app (v 3) (v 0))))
      (by solveTree11121 std)
    obtain ⟨y,my,ey⟩ := select rr (by
      intro n _
      by_cases h : V.mem z (V.app a (V.app t n))
      · exact ⟨V.one,(two_iff V.laws _).mpr (.inr rfl),iff_of_true rfl h⟩
      exact ⟨V.empty,(two_iff V.laws _).mpr (.inl rfl),iff_of_false (one_ne V.laws).symm h⟩)
    exact ⟨y,(law.alg.1 _).mpr my,fun n mn => (binary_value my mn).symm.trans (ey n mn)⟩)
  refine ⟨T,bit_observation law.alg.2.1 law.alg (IU11122.enumerate_nat V) mT ?_,ev⟩
  intro i mi
  exact ⟨_,law.field (ma.2 _ (mt.2 _ mi).1).1,fun z mz => (ev z mz i mi).symm⟩

theorem OutputList.unique (ma : V.Map x V.omega V.two) (mb : V.Map y V.omega V.two)
    (p : OutputList V a t z x) (q : OutputList V a t z y) : x = y := by
  refine V.map_ext ma mb ?_
  intro i mi
  exact map_at ma ((binary_agree ma mb mi ((p _ mi).trans (q _ mi).symm) _).mpr (mb.2 _ mi).2)

def OutputMatch (V : ZFCModel.{0}) (a v S t : V.obj) :=
  V.Map t V.omega V.omega ∧ ∀ n, V.mem n V.omega → ∀ z, V.mem z S →
    (V.mem z (V.app v n) ↔ V.mem z (V.app a (V.app t n)))

theorem match_outputs (std : StandardApp V) (law : Data V V.omega Y b c g μ)
    (onto : V.Onto a V.omega c) (sy : V.sub S Y)
    (on : ∀ n, V.mem n V.omega → OnWindow V V.omega S (fun x => V.mem x (V.app v n))) :
    ∃ t, OutputMatch V a v S t := by
  obtain ⟨R,hr⟩ := V.relate V.omega V.omega (push a (push v (V.env S)))
    (fun z => ∀ x, V.mem x (z 4) → (V.mem x (V.app (z 3) (z 0)) ↔ V.mem x (V.app (z 2) (z 1))))
    (by solveTree11121 std)
  apply select hr
  intro n mn
  obtain ⟨K,fin,ctl⟩ := on _ mn
  obtain ⟨U,cut⟩ := V.cut S (V.env (V.app v n)) (fun z => V.mem (z 0) (z 1)) (by sets16410)
  have uy : V.sub U Y := fun _ m => sy _ ((cut _).mp m).1
  obtain ⟨B,nb⟩ := neighborhood V Y U K
  obtain ⟨j,mj,eq⟩ := onto _ (nb.field law uy fin)
  refine ⟨j,mj,?_⟩
  change ∀ x, V.mem x S → (V.mem x (V.app v n) ↔ V.mem x (V.app a j))
  intro x mx
  rw [eq,nb.read law.alg.1 uy fin.1 (sy _ mx)]
  refine ⟨fun m => ⟨x,(cut _).mpr ⟨mx,m⟩,fun _ _ => rfl⟩,?_⟩
  rintro ⟨y,my,e⟩
  have my' := (cut _).mp my
  exact (ctl _ _ my'.1 mx e).mp my'.2

end
end IU11121.Spectra.FreshRows
