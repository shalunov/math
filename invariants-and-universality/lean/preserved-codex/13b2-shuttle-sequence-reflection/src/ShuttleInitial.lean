import ShuttleBank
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

theorem signed_initial [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (k : Cut V P V.omegaOne Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (z : Generic (tripleOrder W) I)
    (v : vertical V A) (a : Circuit V X Y U F) (u : V.mem i X) (d : Grid V π)
    (c : compiled V X Y K π i f) (w : constraints V D) (b : V.Map f (C V) D)
    {n m' : (Ext (factor_first z)).obj} (p : signBank (factor_first z) A D f n m') :
    let y := factor_first z
    ∃ G, ∃ g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G,
      let E := extension M g
      let e := checkInclusion M g
      shares W z Q₀ R₀ G e ∧
      ∃ ι : Inclusion (Ext y) E, (∀ x, ι.j (ck y x) = e.j x) ∧
      ∃ N, ∃ w : EdgeName W N,
        let B := secondPresentation W w y
        let l := factor_second z
        let j := checkInclusion B l
        ∃ k : Inclusion (extension B l) E, (∀ x, k.j (j.j x) = ι.j x) ∧
          (∀ t, bothSigns E (ι.j n) (ι.j m') t E.omega ↔ GraphTrace V Q₀ R₀ A f G e t) ∧
          (∀ t, bothSigns (extension B l) (j.j n) (j.j m') t (extension B l).omega ↔
            GraphTrace V Q₀ R₀ A f G e (k.j t)) ∧
          (readerConclusion sys A Q₀ R₀ ∨
            ((∀ t, ¬bothSigns E (ι.j n) (ι.j m') t E.omega) ∧
             (∀ t, ¬bothSigns (extension B l) (j.j n) (j.j m') t (extension B l).omega))) := by
  obtain ⟨G,g,h⟩ := shared_one sys s m z k M
  obtain ⟨ι,r,N,w₀,j,l,q,q'⟩ := signs_base z h b p
  refine ⟨_,g,h,ι,r,N,w₀,j,l,q,q',?_⟩
  by_cases a₀ : readerConclusion sys A Q₀ R₀
  · exact .inl a₀
  have no (t) (i' : GraphTrace V Q₀ R₀ A f G (checkInclusion M g) t) : False :=
    a₀ (read_joint sys s m k M g v a u d c w b i')
  exact .inr ⟨fun t h => no _ ((q t).mp h),fun t h => no _ ((q' t).mp h)⟩

end IU13B2.Dyadic.InternalTree.Loom
