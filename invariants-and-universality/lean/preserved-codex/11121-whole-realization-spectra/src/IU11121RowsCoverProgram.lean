import IU11121RowsFieldProgram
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

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

def ViolatingTable : Prop :=
  ∃ M : ZFCModel.{0}, StandardApp M ∧ ∃ X H h μ q b c f v, PrefixLaw M X H h μ q b c f ∧
    FieldProgram M X b μ H h q v

theorem cover_program (std : StandardApp V) (next : ∀ i, V.mem i J → V.mem (V.succ i) J)
    (book : ScaleBook D₀) (gen : Generic D₀.order G₀) (mk : V.mem k J)
    (law : PrefixLaw (Before book gen mk) ((prefix_generic gen mk).name X)
      ((prefix_generic gen mk).name H) ((prefix_generic gen mk).name h)
      ((prefix_generic gen mk).name μ) ((prefix_generic gen mk).name q)
      ((prefix_generic gen mk).name b) ((prefix_generic gen mk).name c)
      ((prefix_generic gen mk).name f))
    (val : StageCover (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
      (finalMap gen k) (finalMap gen X) (finalMap gen H) (finalMap gen h)
      (finalMap gen μ) (finalMap gen q) (gen.name τ)) :
    ViolatingTable := by
  obtain ⟨u,⟨p,gp,y,py,yu⟩,protect⟩ := force_prefix_law book mk (prefix_generic gen mk) law
  obtain ⟨a,ga,force⟩ := force_cover book gen val
  obtain ⟨r,gr,rp,ra⟩ := gen.directed _ gp _ ga
  obtain ⟨B,alph,fin⟩ := finite_stem_alphabet V
  obtain ⟨C,R,clock⟩ := cell_clock V
  obtain ⟨id,rel⟩ := V.relate V.omega V.omega (V.env V.omega) (fun z => z 1 = z 0)
    (by sets16410)
  obtain ⟨d,md,ev⟩ := select rel (by intro n m;exact ⟨n,m,rfl⟩)
  obtain ⟨s,I,T,Q,sr,bits⟩ := compile_bits book next alph clock (gen.valid r gr) md τ
  obtain ⟨G,gs,g,_⟩ := presented_extension D₀.presentation sr.1
  obtain ⟨t,st⟩ := prefix_exists V s k
  have link := ((sr.trans rp).2.2.2 k mk t y st py).1.trans yu
  have L := protect _ (prefix_generic g mk) ⟨s,gs,t,st,link⟩
  obtain ⟨v,pr⟩ := bits.program alph fin clock.1 std mk (prefix_generic g mk) st
    (prefix_in g mk gs st) L.1
  exact ⟨_,normalized _ _,_,_,_,_,_,_,_,_,v,L,
    pr.field (prefix_generic g mk) ev (fun _ g m =>
      force _ g (g.weaker s m a (sr.trans ra)))⟩

end
end IU11121.Spectra.FreshRows
