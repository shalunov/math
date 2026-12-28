import RelayConesPair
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

theorem StrongSection.triple (s : StrongSection V U H π (l.map coreCut))
    (j : ∀ φ ∈ tripleRequests, φ ∈ l) (r : FirstTrace.Roster V H X P) (i : V.mem Q H) :
    ∃ T L, TripleDomain V H P Q T L := by
  have a := s.accept (ciCoupled 1 2 0) (j _ (by simp [tripleRequests]))
  have b := s.accept (ciCell (ciCoupling 3 4 1 0)) (j _ (by simp [tripleRequests]))
  have w := s.accept (ciCell (ciEntry 3 0 1)) (j _ (by simp [tripleRequests]))
  have z := s.accept ciMeets (j _ (by simp [tripleRequests]))
  obtain ⟨_,g,c⟩ := r.model.product r.order i
  obtain ⟨T,t,m⟩ := a _ g _ (in_push (V.env Q) (fun _ => i) r.order)
  obtain ⟨L,d,u⟩ := cell_cut (J := fun V _ v => coupling V (v 3) (v 4) (v 1) (v 0))
    r.model t t b _ (in_push (V.env X) (fun _ => r.space) s.inner.omega)
  have sub := s.inner.transitive _ t
  refine ⟨T,L,t,d,fun x => (m _).trans (and_iff_right_of_imp ?_),⟨u.1,?_⟩,?_,?_⟩
  · rintro ⟨_,k,_,n,e,_⟩
    exact (c _).mpr ⟨_,_,k,n,e⟩
  · intro x y k n
    exact (u.2 _ _ k n).trans (coupling_exact ⟨s.basis,r.points⟩ (sub _ k) (sub _ n))
  · intro D n
    exact cell_cut (J := fun V _ v => V.atPair (v 3) (v 0) (v 1)) r.model i r.order w
      (V.env D) (fun _ => n)
  intro B x n k
  exact z _ r.order _ (in_push _ (in_push _ (in_push (V.env x) (fun _ => s.inner.transitive _ i _ k) n) d) t)

theorem StrongSection.joint (s : StrongSection V U H π (jointRequests.map coreCut)) :
    jointMasters V H := by
  have a := s.pairs (fun _ i => List.mem_append_left _ i)
  refine ⟨a,fun W => ?_⟩
  obtain ⟨_,_,_,_,r,w,m,z,i,⟨_,k⟩,_⟩ := a.2.2.2 W
  obtain ⟨T,L,d⟩ := s.triple (fun _ b => List.mem_append_right _ b) r m
  have x := (w _).mpr ⟨r.model.ordered r.model.empty r.model.empty,
    (stock_pair W _ _).mpr (empty_stock W)⟩
  exact ⟨_,_,_,_,T,L,r,w,m,z,i,d,⟨_,d.build k x (fun _ h => (V.laws.empty_spec _ h).elim)⟩,
    fun _ _ u => d.joint a.1 a.2.1 r w m z i s.size u⟩

end IU13B2.Dyadic.InternalTree.Loom
