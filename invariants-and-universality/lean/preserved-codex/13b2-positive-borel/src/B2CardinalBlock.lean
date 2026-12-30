import B2GoodCut
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}

def orderedBlock (V : ZFCModel.{0}) (ν J f : V.obj) :=
  V.Map f ν J ∧ V.Onto f ν J ∧
    ∀ i j, V.mem i ν → V.mem j ν → V.mem i j → V.mem (V.app f i) (V.app f j)

theorem goodMarkedSet.block (l : goodMarkedSet V κ B X J) (o : V.Card κ)
    (size : V.AtMost κ J) (s : V.sub ν₀ κ) :
    ∃ K f, V.sub K J ∧ orderedBlock V ν₀ K f ∧ goodMarkedSet V κ B X K := by
  obtain ⟨f,m,u⟩ := increasing_initial_part o l.ordinals size s
  obtain ⟨K,r⟩ := V.cut J (push ν₀ (V.env f)) (fun t =>
    ∃ i, V.mem i (t 1) ∧ V.atPair (t 2) i (t 0)) (by sets16410)
  have h : V.sub K J := fun _ p => ((r _).mp p).1
  refine ⟨K,f,h,⟨⟨m.1,?_⟩,?_,u⟩,l.thin h⟩
  · intro i w
    have b := m.2 i w
    exact ⟨(r _).mpr ⟨b.1,i,w,b.2⟩,b.2⟩
  intro j w
  obtain ⟨_,i,p,q⟩ := (r _).mp w
  exact ⟨i,p,map_at m q⟩

/-- The good-set clause on the right side of Gitman–Welch 6.3,
    stated as an internal size bound. Cardinality of κ is recorded
    separately, as is the rank cut's inaccessibility. -/
def sizeKappaGood (V : ZFCModel.{0}) (κ : V.obj) :=
  ∀ B, V.sub B κ → ∃ X J, goodMarkedSet V κ B X J ∧ V.AtMost κ J

def omegaOneGood (V : ZFCModel.{0}) (κ : V.obj) :=
  ∀ B, V.sub B κ → ∃ X J f, goodMarkedSet V κ B X J ∧ orderedBlock V V.omegaOne J f

theorem sizeKappaGood.first_uncountable (l : sizeKappaGood V κ) (o : V.Card κ)
    (u : V.mem V.omega κ) : omegaOneGood V κ := by
  have s : V.sub V.omegaOne κ := by
    rcases V.laws.omegaOne_spec.2.2 _ o u with e|e
    · rw [e]
      exact fun _ a => a
    exact o.1.1 _ e
  intro B b
  obtain ⟨X,J,h,q⟩ := l B b
  obtain ⟨K,f,_,w,r⟩ := h.block o q s
  exact ⟨X,K,f,r,w⟩

theorem sizeKappaGood.above_woodin (l : sizeKappaGood V κ) (o : V.Card κ)
    (w : Woodin V δ) (u : V.mem δ κ) : omegaOneGood V κ :=
  l.first_uncountable o (o.1.1 _ u _ w.1.2.1)


end IU13B2.Dyadic.InternalTree.Loom
