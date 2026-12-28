import RelayHonestSelect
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

theorem sample_at_decision [Countable V.obj] (sys : System V P L T D₀ φ ψ) (c₀ : Cut V P J Q)
    (j₀ : V.mem J V.omegaTwo) (M : Presentation (internalOrder (cut_order sys.iter.orderOn c₀)))
    {θ₀ : Formula} (u : finiteSlots r₀)
    (h : canEvaluate M θ₀ r₀) (l : List Formula) (size : Count V S) :
    ∃ X A U f B Y G q,
      SampleExtension M (requestNames V ((needList V [θ₀]).choose ++ l)) [θ₀] X A U f B Y G ∧
      supportsReadings V A ∧ reachesCut V M.carrier M.edges A ∧ V.sub S A ∧ (∀ i, V.mem (r₀ i) A) ∧
      forcingPair V U Y (V.app f M.carrier) (V.app f M.edges) B ∧
      fixedDecision V U (V.app f M.carrier) (V.app f M.edges) q (V.app f ∘ r₀) θ₀ ∧
      V.mem q B ∧ sampled V Y f B θ₀ r₀ ∧
      (readSide M r₀ l ↔ ∀ θ ∈ l, Sat V U (requestSlots V
        (V.app f M.carrier) (V.app f M.edges) (V.app f ∘ r₀)) θ) := by
  obtain ⟨p,v,i⟩ := h
  obtain ⟨_,b,j⟩ := generate (internalOrder (cut_order sys.iter.orderOn c₀)) v
  obtain ⟨s,w,L,a⟩ := u.names M
  obtain ⟨R,t⟩ := u
  obtain ⟨N,m⟩ := generic_label V M.carrier
  obtain ⟨x,n⟩ := labels_total V M.carrier V.omega
  obtain ⟨q,y,g⟩ := (evaluated_iff M b θ₀ w m n).mp (i b j)
  obtain ⟨X,A,U,f,B,Y,G,e,supp,route,d,c,k⟩ := sample_at_cut sys c₀ j₀ M
    (requestNames V ((needList V [θ₀]).choose ++ l)) [θ₀] (b.valid _ y) size (N :: x :: (L ++ R))
  have r (j) := k _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append.mpr (.inr (t j)))))
  have o (j) := k _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append.mpr (.inl (a j)))))
  obtain ⟨z,i',f'⟩ := e.uniform w r o m (k _ List.mem_cons_self) n (k _ (by simp)) d g
  refine ⟨X,A,U,f,B,Y,G,_,e,supp,route,c,r,e.pair (k _ List.mem_cons_self) m,z,i',f',?_⟩
  unfold readSide requestSlots
  refine forall_congr' fun θ => forall_congr' fun l' => ?_
  rw [←compose_pair]
  apply Iff.symm
  apply e.hull.sat (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ l')))
  rintro (_|(_|a))
  · exact e.elect.hasP
  · exact e.elect.hasL
  exact r a

end IU13B2.Dyadic.InternalTree.Loom
