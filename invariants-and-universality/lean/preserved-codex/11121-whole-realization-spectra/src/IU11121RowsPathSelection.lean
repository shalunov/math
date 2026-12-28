import IU11121RowsTraceMark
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

variable {b' c' g' μ' Y' : W.obj}

def PathSelection (V : ZFCModel.{0}) (Y h H f : V.obj) :=
  ∀ a, V.mem a Y → (∃ w, V.mem w Y ∧ V.mem w H ∧ MarkedPath V h a w) →
    V.mem (V.app f a) H ∧ MarkedPath V h a (V.app f a)

theorem path_selection (std : StandardApp V) (Y h H : V.obj) :
    ∃ f, V.Map f Y Y ∧ PathSelection V Y h H f := by
  obtain ⟨r,hr⟩ := V.relate Y Y (push Y (push h (V.env H)))
    (fun s => (∃ w, V.mem w (s 2) ∧ V.mem w (s 4) ∧ MarkedPath V (s 3) (s 0) w) →
      V.mem (s 1) (s 4) ∧ MarkedPath V (s 3) (s 0) (s 1))
    (by repeat' first | apply mark_pathD std | apply D.both | apply D.atom | apply D.imp | apply D.some)
  change V.Rel Y Y r (fun a v => (∃ w, V.mem w Y ∧ V.mem w H ∧ MarkedPath V h a w) →
    V.mem v H ∧ MarkedPath V h a v) at hr
  apply select hr
  intro a ma
  by_cases e : ∃ w, V.mem w Y ∧ V.mem w H ∧ MarkedPath V h a w
  · obtain ⟨w,m,k⟩ := e
    exact ⟨w,m,fun _ => k⟩
  exact ⟨a,ma,fun u => (e u).elim⟩

def WordIndex (V : ZFCModel.{0}) (U h : V.obj) :=
  V.Map h U V.omega ∧ V.InjOn h U ∧
  ∀ n v, V.mem n V.omega → V.Map v n V.two → V.mem v U

theorem PathSelection.full {f H' : W.obj} (bc : BaseChange V W ι) (std : StandardApp W)
    (ix : WordIndex V U h)
    (P : Data V V.omega Y b c g μ) (Q : Data W W.omega Y' b' c' g' μ')
    (full : MeetsPositive W b' μ' H') (sel : PathSelection W Y' (ι h) H' f)
    (closed : StreamClosed V W ι f)
    (res : ∀ a, V.Map a V.omega V.two → (V.mem a H ↔ W.mem (ι a) H')) :
    MeetsPositive V b μ H := by
  intro A pos
  obtain ⟨S,cl,sub,ps⟩ := compact_part P pos
  obtain ⟨T,tr⟩ := binary_trace V S
  obtain ⟨a,ma,code⟩ := mark_words ix.1 ix.2.1 (show V.sub T U by
    intro v mv
    obtain ⟨⟨i,mi,k⟩,_⟩ := (tr _).mp mv
    exact ix.2.2 _ _ mi k)
  obtain ⟨D,pd,r⟩ := tr.positive P ps bc std Q
  obtain ⟨w,mw,hw⟩ := full _ pd
  have read := code.lift bc
  obtain ⟨hit,path⟩ := sel _ ((Q.alg.1 _).mpr (bc.stream ma))
    ⟨w,Q.sub pd.1 _ mw,hw,(read.path _).mpr (r _ mw)⟩
  obtain ⟨u,mu,e⟩ := closed a ma
  rw [← e] at hit path
  have br := FrequentTrace.down bc ((read.path _).mp path)
  exact ⟨u,sub _ (tr.returns P cl ((P.alg.1 _).mpr mu) br),(res u mu).mpr hit⟩

def ReflectsFull (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (J : V.obj) (H' : W.obj) :=
  ∀ X b c g μ, Data V J X b c g μ →
    ∃ H, V.sub H X ∧ MeetsPositive V b μ H ∧ ∀ w, V.mem w H → W.mem (ι w) H'

end
end IU11121.Spectra.FreshRows
