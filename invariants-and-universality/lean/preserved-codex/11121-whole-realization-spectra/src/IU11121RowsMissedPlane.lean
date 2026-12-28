import IU11121RowsOftenRanks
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

open IU11121 (Probability UnionOf AE)
open IU11122 (Observed obs_congr obs_not obs_and obs_const obs_imp)
variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}

open IU11121 (Meas Pre ProdSet FirstMarginal)

theorem missed_plane (std : StandardApp V) (law : Law V i B ν p d ρ)
    (r : RankMirror V X b μ i B ν l f)
    (mh : V.Map h V.omega b) (mv : V.Map v V.omega b) :
    ∃ A, V.mem A d ∧ ∀ x y, V.mem x i → V.mem y i →
      (V.atPair A x y ↔ MissedBy V h v (V.app f x) (V.app f y)) := by
  let Q (n z : V.obj) := ∀ x y, z = V.ordered x y →
    V.mem (V.app f y) (V.app v n) → ¬ V.mem (V.app f x) (V.app h n)
  have ask : Question V p V.omega Q :=
    V.relate _ _ (push f (push v (V.env h)))
      (fun e => ∀ x y, e 1 = V.ordered x y →
        V.mem (V.app (e 2) y) (V.app (e 3) (e 0)) →
          ¬ V.mem (V.app (e 2) x) (V.app (e 4) (e 0))) (by solveTree11121 std)
  have read (n x y) : Q n (V.ordered x y) ↔
      (V.mem (V.app f y) (V.app v n) → ¬ V.mem (V.app f x) (V.app h n)) := by
    refine ⟨fun t => t _ _ rfl,?_⟩
    intro t u w e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact t
  have event (n) (mn : V.mem n V.omega) : IU11122.Observed V p d (Q n) := by
    obtain ⟨S,ms,ps⟩ := r.2.2.1.2 _ (mh.2 _ mn).1
    obtain ⟨T,mt,pt⟩ := r.2.2.1.2 _ (mv.2 _ mn).1
    obtain ⟨C,ct⟩ := V.cartesian S T
    have m := law.2.1.2.2.1 _ ⟨_,_,ms,mt,ct⟩
    refine obs_congr (obs_not law.2.1.2.1 ⟨C,m,fun _ _ => Iff.rfl⟩) ?_
    intro z mz
    obtain ⟨x,y,mx,my,rfl⟩ := (law.2.1.1 _).mp mz
    rw [prod_mem ct,ps,pt,and_iff_right mx,and_iff_right my,read]
    exact ⟨fun a b c => a ⟨c,b⟩,fun h a => h a.2 a.1⟩
  obtain ⟨A,ma,t⟩ := ask.all law.2.1.2.1 (V.refl_bound _) event
  exact ⟨A,ma,fun x y mx my => (t _ ((prod_mem law.2.1.1).mpr ⟨mx,my⟩)).trans
    (forall_congr' fun n => imp_congr_right fun _ => read n x y)⟩

end
end IU11121.Spectra.FreshRows
