import IU11121RowsPanelAlphabet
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

def ScheduleSupport (V : ZFCModel.{0}) (f I : V.obj) :=
  ∀ i, V.mem i I ↔ ∃ n p F h a S B, V.atPair f n (stageRecord V p F h a S B) ∧ V.mem i S

theorem scheduleSupportD (V : ZFCModel.{0}) (f I : Nat) :
    V.D (fun z => ScheduleSupport V (z f) (z I)) := by
  unfold ScheduleSupport
  repeat' first | apply recordPairD | apply D.iff | apply D.every | apply D.some |
    apply D.atom | apply D.both

theorem Schedule.support (sc : Schedule D₀ book r X V.omega f) :
    ∃ I, V.sub I J ∧ V.AtMost I V.omega ∧ ScheduleSupport V f I := by
  obtain ⟨g,mg,re⟩ := sc.sequence
  change Records D₀ book r X f g at re
  obtain ⟨F,sm,rf⟩ := (re.run sc mg).range
  obtain ⟨I,sub,si,h⟩ := support_union (J:=J) sm (by
    intro p mp
    obtain ⟨n,rfl⟩ := (rf _).mp mp
    exact (re.valid n).1.1)
  refine ⟨I,sub,si,?_⟩
  intro i
  rw [h]
  constructor
  · rintro ⟨p,mp,dp⟩
    obtain ⟨n,rfl⟩ := (rf _).mp mp
    obtain ⟨_,_,_,_,_,e⟩ := re _ n.num
    exact ⟨_,_,_,_,_,_,_,e.entry,(e.listed.1 i).mpr dp⟩
  rintro ⟨n,p,F',h',a,S,B,m,t⟩
  have mn := (pair_domain sc.1.choose_spec m).1
  obtain ⟨_,_,_,_,_,e⟩ := re _ mn
  obtain ⟨rfl,_,_,_,rfl,_⟩ := sc.unique m e.entry
  exact ⟨_,(rf _).mpr ⟨⟨n,mn⟩,rfl⟩,(e.listed.1 i).mp t⟩

theorem Signal.inside (m : Signal V φ J book.conditions book.edges A R U f i l y)
    (sc : Schedule D₀ book r X V.omega f) (sup : ScheduleSupport V f I) :
    V.mem l V.omega ∧ V.mem i I ∧ ∃ S, V.sub S I ∧ V.sub S i ∧ FiniteSet V S ∧ V.Map y S A := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,earlier,later,act,_,_,panel,my⟩ := m
  obtain ⟨S,L,Y,_,_,_,_,sf,si,pat,_,_,_,_,_,yes⟩ := panel
  have e := sc.read later
  refine ⟨(pair_domain sc.1.choose_spec earlier).1,
    (sup _).mpr ⟨_,_,_,_,_,_,_,later,e.active _ act⟩,S,?_,si,
    finite_of_bound (sub_bound sf) e.small,pat.2.1 _ ((yes _).mp my).1⟩
  exact fun j t => (sup _).mpr ⟨_,_,_,_,_,_,_,later,e.active _ (sf _ t)⟩

theorem Signal.contained (m : Signal V φ J book.conditions book.edges A R U f i l y)
    (sc : Schedule D₀ book r X V.omega f) (sup : ScheduleSupport V f I)
    (box : SignalBox V K A Y) (mi : V.mem i K)
    (closed : ∀ j, V.mem j I → V.mem j i → V.mem j K) :
    V.mem (V.ordered i (V.ordered l y)) Y := by
  obtain ⟨ml,_,S,si,s,fin,my⟩ := m.inside sc sup
  exact box.has mi ml (fun _ a => closed _ (si _ a) (s _ a)) fin my

end
end IU11121.Spectra.FreshRows
