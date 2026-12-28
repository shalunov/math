import IU11121RowsOftenTail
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

variable {test : V.obj → V.obj → Prop}

def MatchesStems (V : ZFCModel.{0}) (test : V.obj → V.obj → Prop) (f : V.obj) :=
  ∀ i x, V.atPair f i x → test i x

structure StemRule (d : MeasuredIteration V Z J) (book : ScaleBook d) (G : Set V.obj)
    (test : V.obj → V.obj → Prop) : Prop where
  yes : ∀ p i x, p ∈ G → SeesStem d book p i x → test i x
  apart : ∀ i x y, test i x → test i y → StemClash V x y → False

omit [Countable V.obj] in
theorem StemRule.matching (r : StemRule D₀ book G₀ test) (gp : p ∈ G₀)
    (a : Shows D₀ book p f) : MatchesStems V test f :=
  fun i x h => r.yes p i x gp (a i x h)

omit [Countable V.obj] in
theorem StemRule.det (r : StemRule D₀ book G₀ test) (pat : Patterns V A F D L Y)
    (mf : V.mem f L) (mg : V.mem g L) (x : MatchesStems V test f)
    (y : MatchesStems V test g) : f = g := by
  by_contra ne
  obtain ⟨i,u,v,ku,kv,c⟩ := pat.2.2.2 f g mf mg ne
  exact r.apart _ _ _ (x _ _ ku) (y _ _ kv) c

theorem StemRule.from_signal (gen : Generic D₀.order G₀) (rule : StemRule D₀ book G₀ test)
    (sc : LayerSchedule D₀ book r X A U f) (re : Records D₀ book r X f g)
    (fus : ExactFusion D₀ g s) (gs : s ∈ G₀)
    (code : AboveFormula φ) (tr : TraceCode V φ J book.conditions book.edges A R U f K T)
    (mi : V.mem i J) (ml : V.mem l V.omega)
    (hit : V.atPair T i (V.ordered l y)) (mat : MatchesStems V test y) :
    ∃ t ∈ PrefixFilter D₀ G₀ i, Shows D₀ book t y := by
  obtain ⟨_,n,p,F,h,a,S,B,q,F',h',a',S',B',H,x,W',rfl,_,e,_,_,_,pan,my⟩ := tr.at.mp hit
  obtain ⟨_,_,_,_,_,later⟩ := re _ (V.laws.infinity.1.2 _ ml)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := sc.1.unique later.entry e
  obtain ⟨_,L,Y,u,c,d,_,_,_,pat,pr,_,he,_,k,yes⟩ := pan
  obtain rfl := (book.table.edges _ mi d).mp he
  have gq := gen.weaker _ gs _ (fus.below ⟨_,V.laws.infinity.1.2 _ ml⟩)
  have read := (prefix_query book code mi).mp k
  obtain ⟨t,z,_,_,gt,mz,_,showZ,_⟩ :=
    read.hit mi (prefix_generic gen mi) (prefix_in gen mi gq pr)
  obtain rfl := rule.det pat ((yes _).mp my).1 mz
    mat (rule.matching ((visible_all gen mi).prior gt) showZ)
  exact ⟨t,gt,showZ⟩

end
end IU11121.Spectra.FreshRows
