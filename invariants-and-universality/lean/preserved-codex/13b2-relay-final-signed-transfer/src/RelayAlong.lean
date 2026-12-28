import RelaySuccessorLift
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

def along (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G) (F : Set (s.world g).obj) :=
  {p | ∃ i, Fiber V a R (segment V G Q) p i ∧ (s.before g).name i ∈ F}

def alongClosure (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G) (F : Set (s.world g).obj) :=
  {p | V.mem p R ∧ ∃ q ∈ along s g F, V.atPair L q p}

theorem along_compatible {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) G}
    {W : Stock (s.world g)} {F : Set (s.world g).obj}
    (h : DyadicTables T D₀ a s.site (s.before g) W) (t : Generic (tripleOrder W) F)
    (b : p ∈ along s g F) (c : q ∈ along s g F) : Bank13B2.common V R L p q := by
  obtain ⟨_,m,n⟩ := b
  obtain ⟨_,u,v⟩ := c
  obtain ⟨_,_,a,i⟩ := t.directed _ n _ v
  exact Rise.back s g W h m u ⟨_,a,i⟩

theorem along_hits {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) G}
    {W : Stock (s.world g)} {F : Set (s.world g).obj}
    (h : DyadicTables T D₀ a s.site (s.before g) W) (t : Generic (tripleOrder W) F)
    (d : DenseOn V R L X) : ∃ p ∈ along s g F, V.mem p X := by
  obtain ⟨_,l⟩ := sheets V a R R
  obtain ⟨_,_,k⟩ := l X
  obtain ⟨_,i,j⟩ := t.meets (sheet_dense s g W h d k).2
  obtain ⟨_,_,_,⟨m,_,n,u,e⟩,r,rfl⟩ := (points s.site (s.before g) k _).mp j
  exact ⟨_,⟨_,⟨m,u,_,r,e⟩,i⟩,n⟩

theorem along_generic {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) G}
    {W : Stock (s.world g)} {F : Set (s.world g).obj}
    (h : DyadicTables T D₀ a s.site (s.before g) W) (t : Generic (tripleOrder W) F) :
    Generic (internalOrder (cut_order s.it.orderOn s.right)) (alongClosure s g F) := by
  have o := cut_order s.it.orderOn s.right
  have v (x) (m : x ∈ along s g F) : V.mem x R := m.choose_spec.1.1
  have l (x) (m : x ∈ along s g F) : x ∈ alongClosure s g F :=
    ⟨v _ m,_,m,o.refl _ (v _ m)⟩
  apply (meeting_iff o).mpr
  refine ⟨fun _ m => m.1,?_,?_,?_,?_⟩
  · obtain ⟨_,n,_⟩ := along_hits h t (X := R) ⟨fun _ i => i,fun _ i => ⟨_,i,o.refl _ i⟩⟩
    exact ⟨_,l _ n⟩
  · rintro _ _ ⟨a,_,b,c⟩ i j
    exact ⟨i,_,b,o.transitive _ _ _ (v _ b) a i c j⟩
  · rintro _ _ ⟨x,p,m,e⟩ ⟨w,q,b,u⟩
    obtain ⟨_,z⟩ := V.cut R (push R (push L (push p (V.env q))))
      (fun s => takesSide V (s 1) (s 2) (s 0) (s 3) ∧ takesSide V (s 1) (s 2) (s 0) (s 4))
      (by unfold takesSide Bank13B2.common; int16410)
    obtain ⟨_,r,i⟩ := along_hits h t (fork_is_dense o (v _ m) (q := q) z)
    obtain ⟨a,j,k⟩ := (z _).mp i
    exact ⟨_,l _ r,o.transitive _ _ _ a (v _ m) x (j.resolve_right (not_not.mpr
      (along_compatible h t r m))) e,o.transitive _ _ _ a (v _ b) w (k.resolve_right
        (not_not.mpr (along_compatible h t r b))) u⟩
  intro D d
  obtain ⟨_,r,i⟩ := along_hits h t d
  exact ⟨_,i,l _ r⟩

end IU13B2.Dyadic.InternalTree.Loom
