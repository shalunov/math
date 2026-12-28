import IU11121RowsStreamSignals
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

def DecodeBit (d : MeasuredIteration V Z J) (book : ScaleBook d) (G : Set V.obj)
    (T n x : V.obj) :=
  ∃ y, V.atPair T x (V.ordered n y) ∧ Seen d book G y

theorem StreamSignals.observed
    (signals : StreamSignals V φ J C E e A X S q p τ c T)
    (h : V.atPair T x (V.ordered n y)) :
    ∃ w F D L Y, V.mem n V.omega ∧ V.mem x V.two ∧
      PanelRow V φ J C E e A X S q n F D L Y ∧ V.mem y L ∧ V.atPair Y y w ∧
      Possible V c e p τ n x w := by
  obtain ⟨n',y',_,x',w,F,D,L,Y,eq,rfl,m⟩ := (signals _).mp h
  obtain ⟨rfl,u⟩ := ordered_inj (M:=V) eq
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) u
  exact ⟨w,F,D,L,Y,m⟩

theorem stream_decode [Countable V.obj] (book : ScaleBook D₀) (code : AboveFormula φ)
    (signals : StreamSignals V φ J book.conditions book.edges D₀.presentation.edges A X S q p τ
      D₀.presentation.carrier T)
    (sc : Scheme V φ J book.conditions book.edges D₀.presentation.edges A X S q)
    (gen : Generic D₀.order G₀)
    (mx : V.Map X V.omega B) (vc : ∀ n, V.mem n V.omega →
      ValueRequirements P V.two p τ n (V.app X n))
    (ec : D₀.presentation.carrier = P.carrier) (ee : D₀.presentation.edges = P.edges)
    (g : Generic O G₀) (gq : q ∈ G₀) (gp : p ∈ G₀)
    (m : (extension P g).Map (g.name τ) (check P g V.omega) (check P g V.two))
    (mn : V.mem n V.omega) :
    DecodeBit D₀ book G₀ T n x ↔ (extension P g).app (g.name τ) (check P g n) = check P g x := by
  constructor
  · rintro ⟨y,k,t,gt,seen⟩
    obtain ⟨w,F,D,L,Y,_,_,⟨_,_,_,pat,h⟩,ml,wy,pos⟩ := signals.observed k
    have read := (pattern_read_iff book code).mp h
    have gw := read.fix_value pat gen gq ml gt seen
    rw [map_at pat.2.2.1 wy] at gw
    rw [ec,ee] at pos
    exact map_at m ((possible_truth P g gp).mp ⟨w,gw,pos⟩)
  intro eq
  obtain ⟨F,D,L,Y,h⟩ := sc.2.2 n mn
  have pat := h.2.2.2.1
  have read := (pattern_read_iff book code).mp h.2.2.2.2
  obtain ⟨t,y,w,gt,my,wy,seen,gw⟩ := read.hit gen gq
  have mw := (pair_domain pat.2.2.1 wy).2
  rw [← map_at mx h.1] at mw
  obtain ⟨z,mz,pos⟩ := (vc n mn _).mp mw
  obtain rfl := (ground_change P g).inject (eq.symm.trans
    (map_at m ((possible_truth P g gp).mp ⟨w,gw,pos⟩)))
  rw [← ec,← ee] at pos
  exact ⟨y,(signals _).mpr ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,mn,mz,h,my,wy,pos⟩,t,gt,seen⟩

end
end IU11121.Spectra.FreshRows
