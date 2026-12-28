import RelayLabelRelation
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

theorem Matched.digit {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) I}
    {B' : (s.world g).obj} (h : Matched (s := s) g k χ H A U f D forms G B')
    {x : (s.world g).obj} (i : (s.world g).mem x (s.world g).omega) :
    relatedAt (s := s) g A f B' x x := by
  let e := checkInclusion s.site (s.before g)
  rw [←e.natural] at i
  obtain ⟨n,n₀,rfl⟩ := (e.members _ _).mp i
  obtain ⟨b,v,j,l⟩ := h.view.old_value (h.view.w.c.hull.digits _ n₀)
  unfold collapsed at l
  rw [h.view.w.c.digit n₀] at l
  exact ⟨_,v,l,(check_eq _ (s.before g) j).symm⟩

theorem Matched.omega {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) I}
    {B' : (s.world g).obj} (h : Matched (s := s) g k χ H A U f D forms G B') :
    relatedAt (s := s) g A f B' (s.world g).omega (s.world g).omega := by
  obtain ⟨r,x,i,_,j⟩ := h.view.parameters
  exact ⟨_,x _,i,(j _ g).1⟩

theorem Matched.link [Countable V.obj] {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) I}
    {B' : (s.world g).obj} (h : Matched (s := s) g k χ H A U f D forms G B') :
    LabelLink (s.world g) (readDomain (checkInclusion s.site (s.before g)) D B')
      (relatedAt (s := s) g A f B') := by
  obtain ⟨_,z⟩ := V.cartesian H Q
  refine ⟨h.view.realized.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun i => h.digit i⟩
  · intro x i
    obtain ⟨_,m,rfl⟩ := (h.view.realized.2.2.2.2.2 _).mp i
    exact ⟨_,_,m,rfl,rfl⟩
  · intro x u v i j
    exact (h.query (ciEq 0 1) (by simp [footprint]) i j i z).mp rfl
  · intro x u y v i j
    exact h.query (ciMem 0 1) (by simp [footprint]) i j i z
  · intro x u y v _ _ i j k
    exact (h.query (ciOrdered 0 1 2) (by simp [footprint]) i j k z).mp
  · intro x u y v _ _ i j k
    exact (h.query (ciEntry 0 1 2) (by simp [footprint]) i j k z).mp
  · intro x u y v i j a b
    exact (h.query (ciInjection 0 1 2) (by simp [footprint]) i j h.omega z).mp ⟨a,b⟩
  · intro x u y v n i j k
    exact (h.query ciUsed (by simp [footprint]) i j (h.digit k) z).mpr
  · intro x u y v i j
    exact (h.query (ciDomain 0 1) (by simp [footprint]) i j i z).mp
  · intro x u i
    exact (h.query (ciFunctional 0) (by simp [footprint]) i i i z).mp
  · intro x u i
    exact (h.query (ciSub 0 1) (by simp [footprint]) i h.omega i z).mp
  intro x u X Y i j
  exact (h.query (ciGraph 1 1 0) (by simp [footprint]) i j i z).mp

end IU13B2.Dyadic.InternalTree.Loom
