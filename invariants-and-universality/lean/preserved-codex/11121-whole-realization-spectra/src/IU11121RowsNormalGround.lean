import IU11121RowsIterationGraphs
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

theorem BaseChange.keeps_card {j : W.obj → V.obj} (bc : BaseChange V W ι)
    (bj : BaseChange W V j) (e : ∀ x, j (ι x) = x) (c : V.Card a) : W.Card (ι a) := by
  refine ⟨bc.ord c.1,?_⟩
  intro d md eq
  obtain ⟨d,memD,rfl⟩ := (bc.members _ _).mp md
  have t := bj.equinum eq
  rw [e,e] at t
  exact c.2 _ memD t

theorem BaseChange.keeps_gch {j : W.obj → V.obj} (bc : BaseChange V W ι)
    (bj : BaseChange W V j) (e : ∀ x, j (ι x) = x) (gch : V.GCH) : W.GCH := by
  have e' (y) : ι (j y) = y := bj.inject (e _)
  intro y cy
  have inf : V.InfiniteCard (j y) := by
    refine ⟨bj.keeps_card bc e' cy.1,?_⟩
    rw [← bj.omega]
    exact cy.2.imp (congrArg _) (fun k => (bj.mem _ _).mpr k)
  obtain ⟨b,n,q⟩ := gch _ inf
  have power : ι (V.power (j y)) = W.power y := by
    apply W.laws.ext
    intro x
    have t := (bc.mem (j x) (V.power (j y))).trans
      ((V.laws.power_spec _ _).trans (bc.sub _ _).symm)
    rw [e',e'] at t
    exact t.trans (W.laws.power_spec _ _).symm
  have a := bc.equinum q
  rw [power] at a
  refine ⟨_,⟨bc.keeps_card bj e n.1,?_,?_⟩,a⟩
  · exact (bj.mem _ _).mp (by rw [e];exact n.2.1)
  intro z cz yz
  have h := n.2.2 _ (bj.keeps_card bc e' cz) ((bj.mem _ _).mpr yz)
  exact h.imp (fun m => (congrArg ι m).trans (e' _))
    (fun m => (bj.mem _ _).mp (by rw [e];exact m))

theorem normal_gch_ground (h : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧ V.GCH ∧ StandardApp V := by
  obtain ⟨V,ct,gch⟩ := gch_ground h
  obtain ⟨G,g,m⟩ := Forcing.generate (trivialOrder V) (p := V.empty) rfl
  let P := trivialCode V
  have inside : ContainsFilter V V id G (V.singleton V.empty) := by
    intro x
    refine (Forcing.singleton_iff V.laws _ _).trans ?_
    exact ⟨fun e => ⟨_,m,e.symm⟩,fun ⟨p,gp,e⟩ => e.symm.trans (g.valid _ gp)⟩
  obtain ⟨j,bj,e,_⟩ := evaluation_lift P g (self_change V) inside
  exact ⟨_,extension_countable P g,(ground_change P g).keeps_gch bj e gch,normalized P g⟩

end
end IU11121.Spectra.FreshRows
