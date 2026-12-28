import RelayInternalTables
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

theorem SampleExtension.box
    (h : SampleExtension M (localRequests V forms) forms X A U f B Y G) :
    BallotBox M forms X A U f B Y G := by
  obtain ⟨Z,k⟩ := V.cartesian U U
  have e : SampleExtension M (requestNames V (needList V forms).choose) forms X A U f B Y G := h
  have v := e.slice.model h.visible k
  exact ⟨h.hull,h.elect,h.visible,Z,k,V.laws.ext _ _ fun x =>
    (h.domain x).trans (v.domain x).symm⟩

def canEvaluate (M : Presentation O) (φ : Formula) (s : Nat → V.obj) :=
  ∃ p, O.valid p ∧ ∀ {G}, ∀ g : Generic O G, p ∈ G → evaluated M g φ s

def sampleTest (M : Presentation O) (φ : Formula) (s : Nat → V.obj) (S : V.obj) :=
  ∃ X A U f B Y G, BallotBox M [φ] X A U f B Y G ∧
    V.sub S A ∧ (∀ i, V.mem (s i) A) ∧
    (∃ N, V.mem N A ∧ genericLabel V M.carrier N) ∧ sampled V Y f B φ s

theorem sample_needed [Countable V.obj] (M : Presentation O)
    (u : finiteSlots r₀) (k : Count V S) (h : canEvaluate M φ r₀) :
    sampleTest M φ r₀ S := by
  obtain ⟨p,v,i⟩ := h
  obtain ⟨I,b,j⟩ := generate O v
  obtain ⟨s,w,L,a⟩ := u.names M
  obtain ⟨R,t⟩ := u
  obtain ⟨N,m⟩ := generic_label V M.carrier
  obtain ⟨x,n⟩ := labels_total V M.carrier V.omega
  obtain ⟨q,y,g⟩ := (evaluated_iff M b φ w m n).mp (i b j)
  obtain ⟨X,A,U,f,B,Y,G,e,d,z,l⟩ := sample_extension M (localRequests V [φ]) [φ]
    (b.valid _ y) k (N :: x :: (L ++ R))
  have r (j) := l _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append.mpr (.inr (t j)))))
  have o (j) := l _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append.mpr (.inl (a j)))))
  have e' : SampleExtension M (requestNames V (needList V [φ]).choose) [φ] X A U f B Y G := e
  exact ⟨_,_,_,_,_,_,_,e.box,z,r,⟨N,l _ (by simp),m⟩,
    (e'.sampled_iff (List.mem_singleton_self φ) m (l _ (by simp)) n (l _ (by simp))
      w r o).mpr ⟨_,d,g⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
