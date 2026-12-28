import IU11121RowsTranspose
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

theorem tensor_exchange (a : CutProduct V x y u) (d : CutProduct V y x v) : u = v := by
  have sub {x y u v} (a : CutProduct V x y u) (d : CutProduct V y x v) : V.sub u v := by
    intro z m
    obtain ⟨A,B,ha,hb,rfl⟩ := read_pos (a.2.2.1.2.1 _ m).1
    obtain ⟨n,mn,h⟩ := (a.2.2.2 _ _ ha hb).mp m
    exact (d.2.2.2 _ _ ha hb).mpr ⟨n,mn,by rw [mul_comm (idx V y n) (idx V x n)];exact h⟩
  exact sub_eq (V := V) (sub a d) (sub d a)

theorem transpose_mass (law : Law V i b μ p d ρ) (ma : V.mem a d)
    (mc : V.mem c d) (sw : ∀ x y, V.mem x i → V.mem y i →
      (V.atPair c x y ↔ V.atPair a y x)) : V.app ρ a = V.app ρ c := by
  obtain ⟨f,mf,fl⟩ := transpose_meas law
  have pr := law.2.2.1
  have prod := law.2.1
  have sig := law.1.2.1.1
  obtain ⟨ν,pn,pushν⟩ := IU11122.push_probability pr prod.2.1 mf
  have box {a t w} (m : V.mem a b) (n : V.mem t b) (h : ProdSet V.toSets a t w) :
      V.app ρ w = V.app ν w := by
    obtain ⟨s,g⟩ := V.cartesian t a
    rw [pushν _ _ (prod.2.2.1 _ ⟨_,_,m,n,h⟩) (prod.2.2.1 _ ⟨_,_,n,m,g⟩)
      (transpose_pre law fl m n h g)]
    exact tensor_exchange (law.2.2.2.1 _ _ _ m n h) (law.2.2.2.1 _ _ _ n m g)
  have mar := (plane_sides law).1
  have man : FirstMarginal V.toSets b i μ ν := by
    intro a m
    obtain ⟨t,g,e⟩ := mar _ m
    exact ⟨t,g,(box m sig.2.1 g).symm.trans e⟩
  refine (unique_joint_bits law.1.1 prod pr pn mar man ?_ a ma).trans (pushν _ _ ma mc ?_)
  · intro a q w z m e h
    obtain ⟨t,n,g⟩ := complement_query law.1.1 q
    have eq : w = t := sub_eq (V := V) (fun x m => (g x).mpr ((e x).mp m))
      (fun x m => (e x).mpr ((g x).mp m))
    exact box m (eq.symm ▸ n) h
  intro z
  by_cases m : V.mem z p
  · obtain ⟨x,y,mx,my,rfl⟩ := (prod.1 _).mp m
    rw [and_iff_right m,fl _ _ mx my]
    exact sw _ _ mx my
  exact iff_of_false (fun k => m (event_subset prod.2.1 mc _ k)) (fun k => m k.1)

end
end IU11121.Spectra.FreshRows
