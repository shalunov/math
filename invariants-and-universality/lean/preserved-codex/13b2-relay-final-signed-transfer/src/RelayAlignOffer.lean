import RelayAlignReturn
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

theorem Reindex.outer_offer [Countable V.obj]
    {forms' : List Formula} {k' χ' H' D' : V.obj}
    (w : Reindex V P L k χ H A U f D forms)
    (w' : Reindex V P L k' χ' H' A₁ U₀ f₀ D' forms')
    {d : Cross.Stage V P L T D₀ X Y b}
    (o : Mounted d N₀ Y₀ Q₀ S₀) (aux : ComparisonHull V P L H' A₁ U₀ f₀ forms' [ciOffer.choose])
    (j : V.mem b A₁) (z : V.mem U A₁) (z' : V.mem S A₁)
    (slot : V.Rel U U S (oldSlot V A f R L a p)) (ti : V.mem τ A₁)
    (sig : oneSignal V A U R L a f τ X Y b B V.omega V.empty p t)
    (res : Rise.Restricted V L X B) (t₀ : V.mem t Y)
    (n : LocalFilter V X L A₁ G) (v : Visible e G₀ (ownFilter V A₁ f₀ G))
    {F' : Set E.obj}
    (hit : t ∈ raisedFilter V A₁ Y L b G E (localValue e G₀ f₀) F') :
    ∃ i ∈ F', namesOffered E (e.j U) (e.j S) (localValue e G₀ f₀ τ) i := by
  obtain ⟨_,_,q,⟨_,q₀,x,i,m,r,pr,l,g,h⟩,a₀⟩ := hit
  have view : PrefixView d k' χ' H' A₁ U₀ f₀ D' forms' [ciOffer.choose] e G G₀ :=
    ⟨aux,w'.pick.2.1,w'.high,j,w'.prod,w'.own_rows j d.left n,v⟩
  have base : PrefixView d k' χ' H' A₁ U₀ f₀ D' forms' (fragmentList ++ localSteps) e G G₀ :=
    ⟨w'.pick.1,w'.pick.2.1,w'.high,j,w'.prod,view.gen,v⟩
  obtain ⟨_,r₀,b₀⟩ := w'.top
  have y₀ := base.joint_masters w'.pick.2.2 (fun _ n => List.mem_append_left _ n)
    (fun _ n => List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ n)))) r₀ b₀
  obtain ⟨W⟩ := stock_exists E
  obtain ⟨_,_,_,_,_,_,ro,_⟩ := y₀.2 W
  have c := w.pick.1.c
  have c' := w'.pick.1.c
  refine ⟨_,h,view.offer List.mem_cons_self q₀ m g pr r ti z z'
    (matched_universe c' z c.transitive c.count).1 (matched_table c' z c.transitive c.count z' slot)
    c.transitive y₀.1.2.2.1.1.toBasis ro ?_⟩
  intro I r w
  exact signal_offer c o r sig res t₀ ⟨w,q₀⟩ a₀ l slot

end IU13B2.Dyadic.InternalTree.Loom
