import IU11121RowsLocalStemChoice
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

def Opposed (V : ZFCModel.{0}) (f g : V.obj) :=
  ∃ i x y, V.atPair f i x ∧ V.atPair g i y ∧ StemClash V x y

def Patterns (V : ZFCModel.{0}) (A F D L Y : V.obj) :=
  FiniteSet V L ∧ (∀ f, V.mem f L → V.Map f F A) ∧ V.Map Y L D ∧
    ∀ f g, V.mem f L → V.mem g L → f ≠ g → Opposed V f g

def Shows (d : MeasuredIteration V Z J) (book : ScaleBook d) (p f : V.obj) :=
  ∀ i x, V.atPair f i x → SeesStem d book p i x

def PatternRead (d : MeasuredIteration V Z J) (book : ScaleBook d) (p L Y : V.obj) :=
  ∀ r, Forcing.Refines d.order r p → ∃ t f w, Forcing.Refines d.order t r ∧ V.mem f L ∧
    V.atPair Y f w ∧ Shows d book t f ∧ Forcing.Refines d.order t w

def PatternPrefix (d : MeasuredIteration V Z J) (book : ScaleBook d) (i u L Y : V.obj) :=
  ∀ v, Forcing.Refines (d.stages i).forcing v u → ∃ a f w b,
    Forcing.Refines (d.stages i).forcing a v ∧ V.mem f L ∧ V.atPair Y f w ∧
    Shows d book a f ∧ Forcing.Prefix V.toSets w i b ∧ Forcing.Refines (d.stages i).forcing a b

theorem Shows.stronger (h : Shows D₀ book p f) (le : Forcing.Refines D₀.order q p) :
    Shows D₀ book q f :=
  fun _ _ m => (h _ _ m).strengthen le

theorem Shows.project (h : Shows D₀ book p f) (mf : V.Map f F A)
    (sub : V.sub F i) (mi : V.mem i J)
    (hp : D₀.order.valid p) (pr : Forcing.Prefix V.toSets p i u) :
    Shows D₀ book u f :=
  fun _ _ m => (h _ _ m).project hp mi (sub _ (pair_domain mf m).1) pr

theorem Patterns.det [Countable V.obj] (tab : Patterns V A F D L Y)
    (h : Shows D₀ book p f) (k : Shows D₀ book p g)
    (hp : D₀.order.valid p) (mf : V.mem f L) (mg : V.mem g L) : f = g := by
  by_contra no
  obtain ⟨_,_,_,a,b,c⟩ := tab.2.2.2 f g mf mg no
  exact SeesStem.exclusive hp (h _ _ a) (k _ _ b) c

theorem PatternRead.project [Countable V.obj] (r : PatternRead D₀ book p L Y)
    (tab : Patterns V A F D L Y) (hp : D₀.order.valid p)
    (mi : V.mem i J) (sub : V.sub F i) (pr : Forcing.Prefix V.toSets p i u) :
    PatternPrefix D₀ book i u L Y := by
  intro v vu
  obtain ⟨s,sp,pv⟩ := lift_initial mi hp pr vu
  obtain ⟨t,f,w,ts,mf,fw,sees,tw⟩ := r s sp
  obtain ⟨a,pa⟩ := prefix_exists V t i
  obtain ⟨b,pb⟩ := prefix_exists V w i
  exact ⟨a,f,w,b,(ts.2.2.2 _ mi _ _ pa pv).1,mf,fw,
    sees.project (tab.2.1 _ mf) sub mi ts.1 pa,pb,(tw.2.2.2 _ mi _ _ pa pb).1⟩

end
end IU11121.Spectra.FreshRows
