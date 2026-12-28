import RelayAlignAgree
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

theorem Reindex.coordinate_return [Countable V.obj]
    {forms' : List Formula} {k' χ' H' D' : V.obj}
    (w : Reindex V P L k χ H A U f D forms)
    (w' : Reindex V P L k' χ' H' A₁ U₀ f₀ D' forms')
    (sys : System V P L T D₀ φ ψ)
    (cmp : ComparisonHull V P L H A U f forms footprint)
    (aux : ComparisonHull V P L H' A₁ U₀ f₀ forms' [ciOffer.choose])
    (int : ∀ θ ∈ asks ciInter, θ ∈ forms')
    (tables : cleanTables V P L A U f p K A₁) (slots : oldSlots V P L A U f A₁)
    (old : V.mem A A₁) (z : V.mem U A₁) (k₀ : V.mem K A₁)
    (j₀ : V.mem (V.app f V.omegaTwo) A₁)
    (j₁ : V.sub (V.app f V.omegaTwo) A₁)
    (cut : Cut V P (V.app f V.omegaTwo) Y)
    (u : boundedRows V A Y K) (g : Generic (internalOrder sys.iter.orderOn) G)
    (d : RowBoard V Y L A₁ (projectedHit V K₁ G)) (m : p ∈ projectedHit V K₁ G)
    (clock : Clock V A₁ A ρ (V.app f V.omegaTwo))
    (inv : ∀ a, V.mem a A → V.mem a V.omegaTwo → V.app ρ (V.app f a) = a)
    (plan : cutRecords V P L A₁ U₀ f₀ ρ V.omega V.empty V.empty (V.app f V.omegaTwo) q K₁)
    (q₀ : q ∈ G)
    (current : LocalFilter V P L A (projectedHit V K (projectedHit V K₁ G)))
    (a₀ : V.mem a A) (a₁ : V.mem a V.omegaTwo)
    (earlier : ∀ x, V.mem x P → V.mem x A → early V x a →
      x ∈ projectedHit V K (projectedHit V K₁ G) → x ∈ G)
    (p₀ : V.mem x P) (xp : V.mem x A) (pr : early V x (V.succ a))
    (i : x ∈ projectedHit V K (projectedHit V K₁ G)) : x ∈ G := by
  obtain ⟨Q,R,X,Y',N,τ,B,N',h,t,y,r,n,τ₀,n',l,l',v,e,w₀,v₀,v₁⟩ := tables _ a₀ a₁
  obtain ⟨s,_,_,_,_,o⟩ := mount sys a₁ h t
  obtain ⟨b₀,_,b₁,_⟩ := w.shorter a₀ a₁
  obtain ⟨s',_,_,_,_,o'⟩ := mount sys b₁ y r
  have j := w.time_in w.height (.inr rfl)
  have sub := V.laws.omegaTwo_spec.1.1.2.1 _ j _ b₀
  have sub' := V.laws.omegaTwo_spec.1.1.2.1 _ j _ (w.cut_limit _ b₀)
  have b := j₁ _ b₀
  have c := w'.pick.1.c.hull.elements _ old w.pick.1.c.hull.count
  have e₀ := d.earlier sys.iter j cut c n k₀ (l.widen (cut_inside y cut sub)) u m v₀
  have e₁ := d.earlier sys.iter j cut c n' k₀
    ((show boundedRows V A Y' N' from w₀.1).widen (cut_inside r cut sub')) u m v₁
  have x₀ := (t _).mpr ⟨p₀,pr⟩
  obtain ⟨t',f',a'⟩ := (e₁ _ x₀).mp i
  have t₀ := (show boundedRows V A Y' N' from w₀.1).pair a'
  have j' := plan _ b₀ b (V.laws.empty_spec _)
  obtain ⟨W⟩ := stock_exists (s.world g)
  obtain ⟨_,vis,hit⟩ := j'.extract w'.pick.1.c o g W clock.map (inv _ a₀ a₁) q₀ y r
    (d.localG.inside _ f').1 t₀.2 f'
  obtain ⟨_,s₀,s₁⟩ := slots _ _ _ a₀ xp t
  have pre := w'.slice_filter sys.iter int y cut b₁ b j j₀ sub d.localG
  have pe := projected_prior l e₀ (fun _ z => (l'.pair z.choose_spec.2).1)
  refine w.align_entry w' o o' aux cmp a₀ b z s₀ s₁ τ₀ ((w₀.2 _ _ xp t₀.2).mp a')
    e t₀.2 x₀ g pre v ?_ ?_ vis hit
  · rw [pe]
    exact candidate_segment sys.iter w.basic a₁ a₀ h current
  rw [pe]
  exact fun _ z => earlier _ ((h _).mp z.2).1 (current.inside _ z.1).1 ((h _).mp z.2).2 z.1

end IU13B2.Dyadic.InternalTree.Loom
