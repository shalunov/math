import RelayLabelSource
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

theorem Matched.last_eq [Countable V.obj] {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) I}
    {B' : (s.world g).obj} (h : Matched (s := s) g k χ H A U f D forms G B')
    (w : Reindex V P L k χ H A U f D forms)
    (o : Mounted s N₀ Y₀ U₀ S₀) (p₁ : V.mem p R)
    (x₀ : V.mem x A) (i₀ : V.mem i A) (pr : Bank13B2.Prefix V p a x)
    (t₀ : V.atPair p a i) (j : x ∈ G) :
    localValue (checkInclusion s.site (s.before g)) B' f i = (s.before g).name i := by
  let e := checkInclusion s.site (s.before g)
  have v : PrefixView s k χ H A U f D forms (fragmentList ++ localSteps) e G B' :=
    ⟨w.pick.1,w.pick.2.1,w.high,h.view.pos,w.prod,h.view.gen,h.view.visible⟩
  obtain ⟨_,b,c⟩ := w.top
  have y := v.joint_masters w.pick.2.2 (fun _ n => List.mem_append_left _ n)
    (fun _ n => List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ n)))) b c
  obtain ⟨W⟩ := stock_exists (s.world g)
  obtain ⟨_,_,_,_,_,_,r,z,_,_,_,u,_⟩ := y.2 W
  have n := v.last_valid o
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    p₁ i₀ x₀ pr t₀ j r z u
  exact h.link.condition ⟨_,i₀,rfl,rfl⟩ ((v.realized.2.2.2.2.2 _).mpr ⟨_,i₀,rfl⟩)
    r.space r.points ((local_valid r z u).mpr n)

end IU13B2.Dyadic.InternalTree.Loom
