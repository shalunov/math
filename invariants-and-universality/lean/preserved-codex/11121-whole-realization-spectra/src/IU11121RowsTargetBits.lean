import IU11121RowsTargetName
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

variable {names : ReplyNames V}

structure TargetBits (it : MeasuredIteration V Z V.omegaTwo) (book : ScaleBook it)
    (names : ReplyNames V) (i s h τ I B C R T Q : V.obj) : Prop where
  valid : it.order.valid s
  active : V.mem i I
  bits : CompiledBits it book s h τ I B C R T Q
  alph : StemAlphabet V B
  fin : ∀ x, V.mem x B → FiniteSet V x
  cells : CellAlphabet V C
  digits : ∀ j, V.mem j V.omega → V.app h j = V.ordered j V.one
  read : ∀ {G} (gen : Generic it.order G), s ∈ G → HasReplies gen names ∧
    ReadsTarget (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
      (finalMap gen i) (gen.name names.target) (gen.name τ)

theorem target_bits [Countable V.obj] (std : StandardApp V) (book : ScaleBook it)
    (gen : Generic it.order G₀) (mi : V.mem i V.omegaTwo) (rnd : V.mem i Z)
    (force : ForcedReplies it p names) (gp : p ∈ G₀) :
    ∃ s h τ I B C R T Q, TargetBits it book names i s h τ I B C R T Q := by
  obtain ⟨a,b,m⟩ := book.complete i mi
  have cal := book.correct i mi a b m _ (prefix_generic gen mi)
  obtain ⟨_,u,gu,du,_⟩ := (calibrated_generic gen mi cal).1
  obtain ⟨τ,q,gq,name⟩ := target_name book gen mi rnd names.target
  obtain ⟨v,gv,vp,vq⟩ := gen.directed _ gp _ gq
  obtain ⟨r,gr,rv,ru⟩ := gen.directed _ gv _ gu
  obtain ⟨B,alph,fin⟩ := finite_stem_alphabet V
  obtain ⟨C,R,clock⟩ := cell_clock V
  obtain ⟨K,sq⟩ := V.cartesian V.omega V.omega
  have one : V.mem V.one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  obtain ⟨h,mh,_,ev⟩ := axis_map std sq one
  have inf := next_inf (V:=V) (next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩
    V.laws.omegaOne_spec) V.laws.omegaTwo_spec
  obtain ⟨s,I,T,Q,sr,bits⟩ := compile_bits book (fun _ m => internal_limit inf m)
    alph clock (gen.valid _ gr) mh τ
  refine ⟨s,h,τ,I,B,C,R,T,Q,sr.1,(bits.dom _).mp ((sr.trans ru).2.2.1 _ du),
    bits,alph,fin,clock.1,ev,?_⟩
  intro G g gs
  have mv := g.weaker _ gs _ (sr.trans rv)
  exact ⟨force g (g.weaker _ mv _ vp),name g (g.weaker _ mv _ vq)⟩

end
end IU11121.Spectra.FreshRows
