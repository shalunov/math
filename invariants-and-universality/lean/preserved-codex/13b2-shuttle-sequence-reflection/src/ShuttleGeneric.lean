import ShuttleImage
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

theorem root_pull [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (z : Generic (tripleOrder W) I) :
    Generic (internalOrder (cut_order s.it.orderOn s.right)) (rootPull V Q₀ R₀ I) := by
  obtain ⟨u,v,c⟩ := root_table s m W
  have get (x) (b : x ∈ I) : ∃ p ∈ rootPull V Q₀ R₀ I, rootSlot V Q₀ p x := by
    obtain ⟨p,h,f⟩ := u _ (z.valid x b)
    exact ⟨p,⟨h,fun _ t => root_unique s h f t ▸ b⟩,f⟩
  obtain ⟨x,h⟩ := z.nonempty
  obtain ⟨p,w,_⟩ := get x h
  have lower (q) (a : q ∈ rootPull V Q₀ R₀ I) :
      ∃ y ∈ I, ∀ p t, V.mem p R₀ → rootSlot V Q₀ p t → Refines (tripleOrder W) t y → V.atPair L p q := by
    by_cases d : ∃ y, rootSlot V Q₀ q y
    · obtain ⟨y,e⟩ := d
      exact ⟨y,a.2 y e,fun p _ i k l => (c p q _ y i a.1 k e).mpr l⟩
    refine ⟨x,h,?_⟩
    intro p _ i _ _
    apply (s.it.order _ _ ((s.right _).mp i).1 ((s.right _).mp a.1).1).mpr
    intro j t b
    obtain rfl := root_single s a.1 b
    exact (d ⟨_,t,b,rfl⟩).elim
  apply (meeting_iff _).mpr
  refine ⟨fun _ t => t.1,⟨p,w⟩,?_,?_,?_⟩
  · intro q r b i j
    refine ⟨i,?_⟩
    intro y f
    obtain ⟨t,a⟩ := root_order s b.1 i j f
    exact z.weaker _ (b.2 _ a) _ ((c _ _ _ _ b.1 i a f).mp j)
  · intro q r b i
    obtain ⟨y,a,k⟩ := lower _ b
    obtain ⟨t,d,f⟩ := lower _ i
    obtain ⟨u,e,l,o⟩ := z.directed _ a _ d
    obtain ⟨p,w,j⟩ := get _ e
    exact ⟨_,w,k _ _ w.1 j l,f _ _ w.1 j o⟩
  intro D d
  obtain ⟨N⟩ := triple_presentation W
  obtain ⟨B,l⟩ := root_image V Q₀ R₀ N.carrier D d.1
  have dense : DenseOn V N.carrier N.edges B := by
    refine ⟨fun _ b => ((l _).mp b).1,?_⟩
    intro y t
    obtain ⟨q,hq,k⟩ := u _ ((N.valid _).mp t)
    obtain ⟨r,b,i⟩ := d.2 _ hq
    obtain ⟨a,j⟩ := root_order s (d.1 _ b) hq i k
    exact ⟨a,(l _).mpr ⟨(N.valid _).mpr (v _ _ (d.1 _ b) j),r,b,j⟩,
      (N.edge _ _).mpr ((c _ _ _ _ (d.1 _ b) hq j k).mp i)⟩
  obtain ⟨y,b,t⟩ := (to_meets N z).meets _ dense
  obtain ⟨q,a,k⟩ := ((l _).mp b).2
  exact ⟨q,a,d.1 _ a,fun _ j => root_unique s (d.1 _ a) k j ▸ t⟩

end IU13B2.Dyadic.InternalTree.Loom
