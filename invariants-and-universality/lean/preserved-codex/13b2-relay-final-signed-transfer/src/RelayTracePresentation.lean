import RelayTraceEquivalence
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

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem table_change (M N : Presentation O) (t : tableCode V X M.carrier M.edges f i T) :
    tableCode V X N.carrier N.edges f i T := by
  have k : N.carrier = M.carrier := V.laws.ext _ _ fun p => (N.valid p).trans (M.valid p).symm
  rw [k]
  obtain ⟨x,y,z,w,a,b,c,d,h⟩ := t
  refine ⟨x,y,z,w,a,b,c,d,?_⟩
  intro p q
  refine (h _ _).trans (and_congr_right fun _ => and_congr_right fun l => ?_)
  have v := (M.valid _).mp l
  unfold responseRow
  exact exists_congr fun u => and_congr_right fun _ =>
    (IU11121.Extension.interpret_iff M _ _ v).trans
      (IU11121.Extension.interpret_iff N _ _ v).symm

theorem recover_change (M N : Presentation O) (M' N' : Presentation O') (b : Generic O' I) :
    recoverAt M M' f i b = recoverAt N N' f i b := by
  obtain ⟨T,h⟩ := table_exists V M.carrier M'.carrier M'.edges f i
  have k := table_change M' N' h
  have c : M.carrier = N.carrier := V.laws.ext _ _ fun p => (M.valid p).trans (N.valid p).symm
  rw [c] at k
  exact (h.hit (M := M) b).symm.trans (k.hit (M := N) b)

theorem round_change (M N : Presentation O) (M' N' : Presentation O') (h : RoundTrip M M' f g i j) :
    RoundTrip N N' f g i j := by
  intro I b
  rw [←recover_change M N M' N' b]
  obtain ⟨y,r⟩ := h b
  exact ⟨y,(recover_change N' M' N M y).trans r⟩

theorem ways_change (M N : Presentation O) (M' N' : Presentation O') (h : TwoWays M M' f g i j) :
    TwoWays N N' f g i j :=
  ⟨round_change M N M' N' h.1,round_change M' N' M N h.2⟩

end IU13B2.Dyadic.InternalTree.Loom
