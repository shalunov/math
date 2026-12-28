import ShuttleTriple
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

theorem root_table [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V) :
    (∀ t, Triple W t → ∃ p, V.mem p R₀ ∧ rootSlot V Q₀ p t) ∧
    (∀ p t, V.mem p R₀ → rootSlot V Q₀ p t → Triple W t) ∧
    ∀ p q x y, V.mem p R₀ → V.mem q R₀ → rootSlot V Q₀ p x → rootSlot V Q₀ q y →
      (V.atPair L p q ↔ Refines (tripleOrder W) x y) := by
  obtain ⟨G,g,_⟩ := generate (internalOrder s.it.orderOn) (blank s.it)
  obtain ⟨B⟩ := stock_exists (s.world g)
  obtain ⟨_,_,_,d,_⟩ := m.evaluated g B
  obtain ⟨j,h,l,r⟩ := zero_map s g
  let e := checkInclusion s.site (s.before g)
  have z : V.empty ∈ segment V G Q₀ := by
    obtain ⟨p,hp⟩ := (s.before g).nonempty
    exact null_unique s.it s.left hp.2 ▸ hp
  have perm (p v) (a : V.mem p R₀) (b : V.atPair p V.empty v) :
      permitted V T V.empty (segment V G Q₀) v := by
    obtain ⟨u,_,c,rfl,k⟩ := ((s.it.conditions _).mp ((s.right _).mp a).1).2 _ _ b
    have q := (s.it.projections.restrict _ s.here _ _ ((s.right _).mp a).1 c).1
    obtain rfl := null_unique s.it s.left ((s.left _).mpr ⟨q,prefix_early c⟩)
    exact ⟨_,z,k⟩
  refine ⟨?_,?_,?_⟩
  · intro t b
    obtain ⟨v,⟨p,w,k⟩,c⟩ := d.full _ (triple_up e B b)
    obtain ⟨u,a,y,_,f⟩ := append_value s.it s.here ((s.left _).mp w.2).1 ((s.left _).mp w.2).2 k
    exact ⟨u,(s.right _).mpr ⟨a,y⟩,v,f,(h v).symm.trans ((congrArg j.j c).trans (l _))⟩
  · rintro p _ a ⟨v,b,rfl⟩
    rw [←h]
    exact triple_up j W (d.names _ (perm p v a b))
  rintro p q _ _ a b ⟨v,c,rfl⟩ ⟨u,k,rfl⟩
  have v₀ := perm p v a c
  have u₀ := perm q u b k
  rw [←h,←h]
  constructor
  · intro i
    obtain ⟨w,f,t⟩ := ((s.it.order _ _ ((s.right _).mp a).1 ((s.right _).mp b).1).mp i) _ _ k
    obtain rfl := ((s.it.conditions _).mp ((s.right _).mp a).1).1.2.1 _ _ _ c f
    apply triple_refine_up j W (W := B)
    refine ⟨d.names _ v₀,d.names _ u₀,(d.compares _ _ v₀ u₀).mpr ?_⟩
    rcases t with t|⟨o,f,t⟩
    · exact .inl t
    have w := (s.it.projections.restrict _ s.here _ _ ((s.right _).mp a).1 f).1
    obtain rfl := null_unique s.it s.left ((s.left _).mpr ⟨w,prefix_early f⟩)
    exact .inr ⟨_,z,t⟩
  intro i
  have o := triple_refine_up e B i
  change Refines _ ((checkInclusion _ _).j _) ((checkInclusion _ _).j _) at o
  erw [r ((s.before g).name v),r ((s.before g).name u)] at o
  apply (s.it.order _ _ ((s.right _).mp a).1 ((s.right _).mp b).1).mpr
  intro x w t
  obtain rfl := root_single s b t
  obtain rfl := ((s.it.conditions _).mp ((s.right _).mp b).1).1.2.1 _ _ _ k t
  refine ⟨v,c,?_⟩
  rcases (d.compares _ _ v₀ u₀).mp o.2.2 with y|⟨p₀,j₀,k₀⟩
  · exact .inl y
  obtain rfl := null_unique s.it s.left j₀.2
  exact .inr ⟨_,zero_prefix V p,k₀⟩

end IU13B2.Dyadic.InternalTree.Loom
