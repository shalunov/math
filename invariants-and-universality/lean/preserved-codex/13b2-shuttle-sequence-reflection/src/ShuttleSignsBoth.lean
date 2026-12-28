import ShuttleActualShorter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def CapturedSequence (z : Generic (tripleOrder W) I) (B : V.obj) (j : Inclusion V E)
    (l : Inclusion (Ext (factor_first z)) E) (u Z' : E.obj) :=
  ∃ X Y K U F i π t, Circuit V X Y U F ∧ V.mem i X ∧ Grid V π ∧
    (∀ x, E.mem x (C E) → (E.mem x Z' ↔ pairedTest E (j.j X) (j.j Y) (j.j K) (j.j π) (j.j i) x t)) ∧
    ∃ D f n m, constraints V D ∧ V.Map f (C V) D ∧ compiled V X Y K π i f ∧
      signBank (factor_first z) B D f n m ∧ bothSigns E (l.j n) (l.j m) t E.omega ∧
      (∀ y, bothSigns E (l.j n) (l.j m) y E.omega ↔ jointPoint V B X Y K π i j u y) ∧
      let A := Ext (factor_first z)
      ∃ α β₀ k, SignSequence A n m α β₀ k ∧ simultaneous A n m k ∧
        simultaneous E (l.j n) (l.j m) (l.j k) ∧ ActualShorter z B f n m k

theorem signs_both [Countable V.obj] (z : Generic (tripleOrder W) I)
    (ch : CH V) (v : vertical V B) (j : Inclusion V E) (l : Inclusion (Ext (factor_first z)) E)
    (d : ∀ x, l.j (ck (factor_first z) x) = j.j x) (r : j.j V.omegaOne = E.omegaOne)
    {u Z' : E.obj} (p : captured (factor_first z) B j l u Z') :
    CapturedSequence z B j l u Z' := by
  obtain ⟨X,Y,K,U,F,i,π,t,a,h,w,o,D,f,n,m,c,b,k,s,g,p',_⟩ := p
  obtain ⟨n₀,m₀⟩ := banks_small (factor_first z) ch b s
  have y := side_level (factor_first z) a h k b s
  obtain ⟨α,β₀,r₀,q⟩ := sequence_exists y l g n₀ m₀
  have e := (congrArg l.j (collapse_one (factor_first z))).symm.trans ((d V.omegaOne).trans r)
  exact ⟨X,Y,K,U,F,i,π,t,a,h,w,o,D,f,n,m,c,b,k,s,g,p',α,β₀,r₀,q,q.tail,
    (q.shared l e).1,actual_shorter z ch v a h w k c b s q⟩

end IU13B2.Dyadic.InternalTree.Loom
