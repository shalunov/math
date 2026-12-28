import IU11121RowsEarlierTest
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

def DecidedBy (V : ZFCModel.{0}) (ψ : Formula) (c e τ z x b : V.obj) :=
  ∃ D, (∀ p, V.mem p D ↔ V.mem p c ∧ Assertion V ψ c e τ z x p) ∧ EarlierTest V e D b

theorem decidedD (V : ZFCModel.{0}) (ψ : Formula) (c e τ z x b : Nat) :
    V.D (fun s => DecidedBy V ψ (s c) (s e) (s τ) (s z) (s x) (s b)) := by
  unfold DecidedBy
  repeat' first | apply assertD | apply earlierD | apply D.atom | apply D.iff |
    apply D.some | apply D.every | apply D.both

theorem assertion_down [Countable V.obj] (P : Presentation O)
    (h : ∀ p, V.mem p D ↔ V.mem p P.carrier ∧ Assertion V ψ P.carrier P.edges τ z x p) :
    ∀ p q, V.mem p D → Forcing.Refines O q p → V.mem q D := by
  intro p q mp qp
  have yes := (assertion_iff P qp.2.1).mp ((h p).mp mp).2
  exact (h q).mpr ⟨(P.valid _).mpr qp.1,(assertion_iff P qp.1).mpr
    fun G g gq => yes G g (g.weaker _ gq _ qp)⟩

theorem decided_by [Countable V.obj] {it : MeasuredIteration V Z V.omegaTwo}
    (small : SmallAntichains it.presentation) (ψ : Formula) (τ z x : V.obj) :
    ∃ b, V.mem b V.omegaTwo ∧ DecidedBy V ψ it.presentation.carrier it.presentation.edges τ z x b := by
  let P := it.presentation
  obtain ⟨D,h⟩ := V.cut P.carrier (push P.carrier (push P.edges (push τ (push z (V.env x)))))
    (fun s => Assertion V ψ (s 1) (s 2) (s 3) (s 4) (s 5) (s 0)) (by apply assertD)
  have hd : ∀ p, V.mem p D ↔ V.mem p P.carrier ∧ Assertion V ψ P.carrier P.edges τ z x p := h
  obtain ⟨b,m,u⟩ := earlier_test (it:=it) small (fun _ a =>
    (P.valid _).mp ((h _).mp a).1) (assertion_down P hd)
  exact ⟨b,m,D,hd,u⟩

theorem DecidedBy.enlarge (dec : DecidedBy V ψ c e τ z x b) (sub : V.sub b a) :
    DecidedBy V ψ c e τ z x a := by
  obtain ⟨D,h,u⟩ := dec
  exact ⟨D,h,u.enlarge sub⟩

theorem DecidedBy.prefix [Countable V.obj] (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (dec : DecidedBy V ψ D₀.presentation.carrier D₀.presentation.edges τ z x i) :
    ψ.holds gen.mem (push (gen.name z) (push (check D₀.presentation gen x)
      ((extension D₀.presentation gen).env (gen.name τ)))) ↔
    ∃ p ∈ PrefixFilter D₀ G₀ i, Assertion V ψ D₀.presentation.carrier
      D₀.presentation.edges τ z x p := by
  rw [assertion_truth D₀.presentation gen]
  obtain ⟨D,h,u⟩ := dec
  constructor
  · rintro ⟨p,gp,t⟩
    obtain ⟨q,gq,mq,s⟩ := u.hit D₀.presentation (assertion_down D₀.presentation h)
      gen gp ((h _).mpr ⟨(D₀.presentation.valid _).mpr (gen.valid _ gp),t⟩)
    exact ⟨q,(prefix_equiv gen mi (gen.valid _ gq) (fun _ ⟨_,k⟩ => s _ _ k)).mpr gq,
      ((h _).mp mq).2⟩
  rintro ⟨p,pg,t⟩
  have hp := (initial_inclusion D₀ mi ((prefix_generic gen mi).valid _ pg)).1
  exact ⟨p,prefix_inclusion gen mi hp pg,t⟩

end
end IU11121.Spectra.FreshRows
