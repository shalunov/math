import RelayShelfSample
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

theorem ciShortSupport (p a : Nat) : codesIn (fun V _ s => early V (s p) (s a)) := by
  apply ciChange (ciForeachEntry p (ciMem 1 (a+2)))
  exact fun _ _ _ _ _ =>
    ⟨fun k x ⟨v,j⟩ => k x v j,fun k x y j => k x ⟨y,j⟩⟩

theorem ciSubgraph : codesIn (fun V _ s =>
    ∃ p q, V.mem p (s 1) ∧ V.mem q (s 1) ∧ s 0 = V.ordered p q) := by
  apply ciChange (ciBex 1 (ciBex 2 (ciOrdered 2 1 0)))
  exact fun _ _ _ _ _ =>
    ⟨fun ⟨p,i,q,j,u⟩ => ⟨p,q,i,j,u⟩,fun ⟨p,q,i,j,u⟩ => ⟨p,i,q,j,u⟩⟩

noncomputable def sliceLaws := basicLaws [(ciShortSupport 0 1).choose,ciSubgraph.choose]

theorem from_sep {K : LocalFact} (j : codesIn (fun V _ s => K V s))
    (i : admitsCut V U j.choose) (t : V.isTrans U) (n : V.mem x U) (m : ∀ n, V.mem (r₀ n) U) :
    ∃ A, V.mem A U ∧ ∀ p, V.mem p A ↔ V.mem p x ∧ K V (push p r₀) := by
  obtain ⟨A,k,c⟩ := i x n r₀ m
  exact ⟨A,k,fun p => (c p).trans (and_congr_right fun v =>
    j.choose_spec _ _ t _ (in_push _ m (t _ n _ v)))⟩

theorem read_prefix (t : V.isTrans U) (w : V.mem V.omega U) (k : V.mem π U) (g : Grid V π)
    (a₀ : ∀ θ ∈ sliceLaws, Sat V U r₀ θ)
    (m : V.mem P U) (n : V.mem L U) (o : OrderOn V P L) (v : V.mem a U) :
    ∃ Q R, V.mem Q U ∧ V.mem R U ∧ Cut V P a Q ∧ edgeCut V L Q R ∧ exactGraph V Q R := by
  have s := (basicLaws.section _ t w k g a₀).2
  obtain ⟨Q,i,c⟩ := from_sep (ciShortSupport 0 1) (s _ List.mem_cons_self) t m
    (r₀ := V.env a) (fun _ => v)
  obtain ⟨R,j,b⟩ := from_sep ciSubgraph (s _ (List.mem_cons_of_mem _ List.mem_cons_self)) t n
    (r₀ := V.env Q) (fun _ => i)
  have d : edgeCut V L Q R := b
  have l : Cut V P a Q := c
  exact ⟨Q,R,i,j,l,d,graph_order (d.showOrder (cut_order o l)),fun z h => ((d _).mp h).2⟩

end IU13B2.Dyadic.InternalTree.Loom
