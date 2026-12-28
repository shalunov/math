import RelayFallenPreserve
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

open IU11121.Hull

theorem sampled_actual (M : Presentation O) (g₀ : Generic O G)
    (u : finiteSlots r₀) (k : Count V S) (h : evaluated M g₀ φ r₀) :
    ∃ X A U f B Y, InnerHull V (ownDense :: requestNames V []) X A U f ∧
      V.sub S A ∧ (∀ i, V.mem (r₀ i) A) ∧ V.isTrans Y ∧ V.sub U Y ∧
      V.mem B Y ∧ V.mem V.omega Y ∧ sampled V Y f B φ r₀ := by
  obtain ⟨s,w,L,a⟩ := u.names M
  obtain ⟨R,t⟩ := u
  obtain ⟨N,m⟩ := generic_label V M.carrier
  obtain ⟨x,n⟩ := labels_total V M.carrier V.omega
  obtain ⟨q,y,g⟩ := (evaluated_iff M g₀ φ w m n).mp h
  obtain ⟨X,A,U,f,B,Y,F,e,d,c,b⟩ :=
    sample_extension M (requestNames V []) [φ] (g₀.valid _ y) k (N :: x :: (L ++ R))
  have r (j) := b _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append.mpr (.inr (t j)))))
  have o (j) := b _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append.mpr (.inl (a j)))))
  exact ⟨_,_,_,_,_,_,e.hull,c,r,e.transitive,e.old,(e.pair (b _ List.mem_cons_self) m).filter,
    e.omega,(e.sampled_iff List.mem_cons_self m (b _ List.mem_cons_self) n (b _ (by simp))
      w r o).mpr ⟨_,d,g⟩⟩

theorem finiteSlots.decision (z : finiteSlots r₀) (U P L q i : V.obj) :
    finiteSlots (decisionSlots U P L q i r₀) :=
  ((((z.prepend i).prepend q).prepend L).prepend P).prepend U

end IU13B2.Dyadic.InternalTree.Loom
