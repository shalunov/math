import RelayInternalWindowWrite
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

def readSide (M : Presentation O) (s : Nat → V.obj) (l : List Formula) :=
  ∀ θ ∈ l, θ.holds V.mem (requestSlots V M.carrier M.edges s)

theorem sample_tests [Countable V.obj] (M : Presentation O) (u : finiteSlots r₀)
    (h : canEvaluate M φ r₀) (l : List Formula) :
    ∃ X A U f B Y G,
      SampleExtension M (requestNames V l) [φ] X A U f B Y G ∧
      (∀ i, V.mem (r₀ i) A) ∧
      forcingPair V U Y (V.app f M.carrier) (V.app f M.edges) B ∧
      sampled V Y f B φ r₀ ∧
      (readSide M r₀ l ↔ ∀ θ ∈ l, Sat V U (requestSlots V
        (V.app f M.carrier) (V.app f M.edges) (V.app f ∘ r₀)) θ) := by
  obtain ⟨p,v,i⟩ := h
  obtain ⟨I,b,j⟩ := generate O v
  obtain ⟨s,w,L,a⟩ := u.names M
  obtain ⟨R,t⟩ := u
  obtain ⟨N,m⟩ := generic_label V M.carrier
  obtain ⟨x,n⟩ := labels_total V M.carrier V.omega
  obtain ⟨q,y,g⟩ := (evaluated_iff M b φ w m n).mp (i b j)
  have d₀ : Count V V.omega := V.refl_bound _
  obtain ⟨X,A,U,f,B,Y,G,e,d,_,k⟩ := sample_extension M (requestNames V l) [φ]
    (b.valid _ y) d₀ (N :: x :: (L ++ R))
  have r (j) := k _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append.mpr (.inr (t j)))))
  have o (j) := k _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append.mpr (.inl (a j)))))
  refine ⟨_,_,_,_,_,_,_,e,r,e.pair (k _ (by simp)) m,
    (e.sampled_iff (List.mem_singleton_self φ) m (k _ (by simp)) n (k _ (by simp))
      w r o).mpr ⟨_,d,g⟩,?_⟩
  unfold readSide requestSlots
  refine forall_congr' fun θ => forall_congr' fun z => ?_
  rw [←compose_pair]
  apply Iff.symm
  apply e.hull.sat (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr z)))
  rintro (_|(_|a))
  · exact e.elect.hasP
  · exact e.elect.hasL
  exact r a

end IU13B2.Dyadic.InternalTree.Loom
