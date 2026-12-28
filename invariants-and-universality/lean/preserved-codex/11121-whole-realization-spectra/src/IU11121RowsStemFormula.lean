import IU11121RowsStemTests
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

def AboveFormula (φ : Formula) :=
  ∀ M : ZFCModel.{0}, StandardApp M → ∀ s, φ.holds M.mem s ↔ AllAbove M (s 0) (s 1)

def StemSyntax (V : ZFCModel.{0}) (φ : Formula) (J C E p i x : V.obj) :=
  V.mem i J ∧ ∃ u t c e b, V.atPair C i c ∧ V.atPair E i e ∧ Forcing.Prefix V.toSets p i u ∧
    V.atPair p i t ∧ Checked V c x b ∧
    Interpret V e (push t (V.env b)) (stableSentence φ) u

theorem stemSyntaxD (V : ZFCModel.{0}) (φ : Formula) (J C E p i x : Nat) :
    V.D (fun z => StemSyntax V φ (z J) (z C) (z E) (z p) (z i) (z x)) := by
  have ig (e t b u : Nat) :
      V.D (fun z => Interpret V (z e) (push (z t) (V.env (z b))) (stableSentence φ) (z u)) := by
    refine (dInterpret V (stableSentence φ) e u (push t (fun _ => b))).congr ?_
    intro s
    have he : (fun a => s (push t (fun _ => b) a)) = push (s t) (V.env (s b)) := by
      funext a
      cases a <;> rfl
    rw [he]
  unfold StemSyntax
  repeat' first | apply ig | apply dChecked | apply prefixD | apply D.atPair | apply D.atom |
    apply D.some | apply D.both

theorem stem_iff [Countable V.obj] (book : ScaleBook D₀) (code : AboveFormula φ)
    (hp : D₀.order.valid p) :
    StemSyntax V φ J book.conditions book.edges p i x ↔ SeesStem D₀ book p i x := by
  have sp : Supported V J p := hp.1.1
  constructor
  · rintro ⟨mi,u,t,c,e,b,mc,me,pu,pt,hb,h⟩
    obtain rfl := (book.table.conditions _ mi _).mp mc
    obtain rfl := (book.table.edges _ mi _).mp me
    let P := book.table.code i mi
    refine ⟨mi,⟨_,pt⟩,?_⟩
    intro v pv G g vg
    obtain rfl := unique_prefix V.laws pu pv
    rw [sp.eval pt,check_eq P g hb]
    have tr := (always_iff P (valid_prefix hp.1 mi pu).1 (push t (V.env b)) φ).mp h G g vg
    exact (code _ (normalized P g) (g.name ∘ push t (V.env b))).mp tr
  rintro ⟨mi,dp,h⟩
  let P := book.table.code i mi
  obtain ⟨u,pu⟩ := prefix_exists V p i
  obtain ⟨b,hb⟩ := labels_total V P.carrier x
  refine ⟨mi,u,_,_,_,b,(book.table.conditions _ mi _).mpr rfl,
    (book.table.edges _ mi _).mpr rfl,pu,sp.at dp,hb,?_⟩
  apply (always_iff P (valid_prefix hp.1 mi pu).1 _ φ).mpr
  intro G g ug
  have seen := h _ pu G g ug
  rw [check_eq P g hb] at seen
  exact (code _ (normalized P g) (g.name ∘ push (V.app p i) (V.env b))).mpr seen

end
end IU11121.Spectra.FreshRows
