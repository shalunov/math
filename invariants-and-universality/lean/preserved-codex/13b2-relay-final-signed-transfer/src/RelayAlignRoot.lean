import RelayRowReality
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

theorem Reindex.returns_root [Countable V.obj] (w : Reindex V P L k χ H A U f D forms)
    (cmp : ComparisonHull V P L H A U f forms footprint)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (o : Mounted s N₀ Y₀ U₀ S₀)
    (int : ∀ θ ∈ asks ciInter, θ ∈ forms)
    (j : V.mem J V.omegaTwo) (j₀ : V.mem J A) (j₁ : V.mem V.empty J)
    (cut : Cut V P J Y) (g : Generic (internalOrder s.it.orderOn) G)
    (d : LocalFilter V Y L A (projectedHit V K G))
    (clock : Clock V A Z ρ J)
    (plan : cutRecords V P L A U f ρ V.omega V.empty V.empty J q K)
    (q₀ : q ∈ G) (y₀ : rootValue V Q₀ R₀ (projectedHit V K G) x y) :
    rootValue V Q₀ R₀ G x y := by
  obtain ⟨t,⟨t₀,t₁⟩,v,h,l⟩ := y₀
  have c := plan _ j₁ w.basic.1 (V.laws.empty_spec _)
  obtain ⟨W⟩ := stock_exists (s.world g)
  obtain ⟨B,vis,_,_,p,⟨_,p₁,m,i,m₀,i₀,pr,b,r,u⟩,a⟩ :=
    c.extract w.pick.1.c o g W clock.map clock.starts q₀ s.left s.right (d.inside _ t₀).1 t₁ t₀
  have pre := w.slice_filter s.it int s.left cut s.here w.basic.1 j j₀
    (fun _ z => (V.laws.empty_spec _ z).elim) d
  have mat : Matched (s := s) g k χ H A U f D forms (segment V (projectedHit V K G) Q₀) B := by
    refine ⟨⟨cmp,w.pick.2.1,w.high,w.basic.1,w.prod,w.own_rows w.basic.1 s.left pre,vis⟩,?_⟩
    intro x z
    obtain ⟨_,v⟩ := (s.before g).nonempty
    rw [null_unique s.it s.left z.2,←null_unique s.it s.left v.2]
    exact v.1
  rw [mat.last_eq w o p₁ m₀ i₀ pr b r] at u
  obtain ⟨_,_,_,_,back,_⟩ := o.evaluated g W
  have k : p ∈ segment V G R₀ := (back _ _ p₁ pr).mpr
    ⟨⟨mat.included _ r,r.2⟩,fun _ z => Rise.functional s p₁ b z ▸ u⟩
  exact ⟨t,⟨g.weaker _ k.1 _ ⟨g.valid _ k.1,((s.right _).mp t₁).1,a⟩,t₁⟩,v,h,l⟩

end IU13B2.Dyadic.InternalTree.Loom
