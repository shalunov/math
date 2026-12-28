import IU11121RowsFrozenBits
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

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

variable {D' Y' F' y' r' S' : W.obj}

def RootPatch (V : ZFCModel.{0}) (S h k r E : V.obj) :=
  V.sub E V.omega ∧ ∀ i, V.mem i V.omega →
    (¬V.mem i k → ¬V.mem (V.app h i) E) ∧
    (V.mem i k → ∀ z, V.mem z S →
      (V.app z (V.app h i) = V.app (V.app r i) V.empty ↔ ¬V.mem (V.app h i) E))

theorem root_patch (std : StandardApp V) (law : Data V V.omega Y b c g μ)
    (pos : IU11121.Positive V.toSets b μ S) (sp : SpareMap V h)
    (mk : V.mem k V.omega) (r : V.obj) :
    ∃ H E, IU11121.Positive V.toSets b μ H ∧ V.sub H S ∧ RootPatch V H h k r E := by
  have sub := V.omega_ord.1 _ mk
  obtain ⟨p,mp,ev⟩ := restrict_map (V:=V) sp.1 sub
  let n : Iℕ V := ⟨k,mk⟩
  obtain ⟨K,sk,fk,hit⟩ := finite_cover_by_map mp n.finite
  obtain ⟨H,w,ph,hs,_,fix⟩ := positive_freeze std law pos (K:=K) ⟨sk,fk⟩
  obtain ⟨E,cut⟩ := V.cut V.omega (push k (push h (push r (V.env w)))) (fun e =>
    ∃ i, V.mem i (e 1) ∧ V.atPair (e 2) i (e 0) ∧
      ¬ V.app (e 4) (e 0) = V.app (V.app (e 3) i) V.empty) (by solveTree11121 std)
  change ∀ x, V.mem x E ↔ V.mem x V.omega ∧ ∃ i, V.mem i k ∧ V.atPair h i x ∧
    ¬V.app w x = V.app (V.app r i) V.empty at cut
  refine ⟨H,E,ph,hs,fun _ m => ((cut _).mp m).1,?_⟩
  intro i mi
  have red (m : V.mem (V.app h i) E) :
      V.mem i k ∧ ¬V.app w (V.app h i) = V.app (V.app r i) V.empty := by
    obtain ⟨_,j,mj,e,t⟩ := (cut _).mp m
    obtain rfl := sp.2.1 _ _ (sub _ mj) mi (map_at sp.1 e)
    exact ⟨mj,t⟩
  refine ⟨fun no m => no (red m).1,?_⟩
  intro ik z mz
  have m := hit _ ik
  rw [ev _ ik] at m
  rw [fix z mz _ m]
  exact ⟨fun eq u => (red u).2 eq,fun no => Classical.byContradiction fun e =>
    no ((cut _).mpr ⟨(sp.1.2 _ mi).1,i,ik,(sp.1.2 _ mi).2,e⟩)⟩

theorem RootPatch.read (pat : RootPatch V S h k r E) (sp : SpareMap V h)
    (nr : Node V.toSets .random N r k) (pt : WindowPoint V W ι V.omega H H₁)
    (sub : V.sub H S) (mi : V.mem i k) :
    W.app H₁ (ι (V.app h i)) = ι (V.app (V.app r i) V.empty) ↔ ¬V.mem (V.app h i) E := by
  have m := V.omega_ord.1 _ nr.1 _ mi
  have v := (sp.1.2 _ m).1
  have fin : FiniteSubset V.toSets (V.singleton (V.app h i)) V.omega :=
    ⟨fun _ l => ((singleton_iff V.laws _ _).mp l).symm ▸ v,fin_single V _⟩
  obtain ⟨z,mz,e⟩ := pt.match_at fin
  have eq := e _ ((pt.bc.mem _ _).mpr ((singleton_iff V.laws _ _).mpr rfl))
  rw [pt.bc.app (pt.bits _ mz) v] at eq
  rw [← eq,pt.bc.inject.eq_iff]
  exact (pat.2 i m).2 mi z (sub _ mz)

end
end IU11121.Spectra.FreshRows
