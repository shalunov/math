import RelayThreadRecover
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

theorem ciInter : codesIn (fun V _ s =>
    ∀ i, V.mem i (s 0) ↔ V.mem i (s 1) ∧ V.mem i (s 2)) := by
  apply ciChange (ciAll (ciIff (ciMem 0 1) (ciAnd (ciMem 0 2) (ciMem 0 3))))
  intro V H h r m
  exact ⟨fun b t => ⟨fun i => (b _ (h _ (m 0) _ i)).mp i,
    fun i => (b _ (h _ (m 1) _ i.1)).mpr i⟩,fun b t _ => b t⟩

theorem Reindex.slice_demand (w : Reindex V P L k χ H A U f D forms)
    (it : Iteration V P L T D₀) (m : ∀ φ ∈ asks ciInter, φ ∈ forms)
    (q : Cut V P a Q) (r : Cut V P J R) (a₀ : V.mem a V.omegaTwo)
    (j : V.mem J V.omegaTwo) (j₀ : V.mem J A) (sub : V.sub a J)
    (v : V.mem X A) (x : DenseOn V Q L X) :
    ∃ Y, V.mem Y A ∧ DenseOn V R L Y ∧
      ∀ y, V.mem y Y → V.mem y A → ∃ z, V.mem z X ∧ V.mem z A ∧ V.atPair L y z := by
  obtain ⟨B,b,l,z⟩ := w.basic.2.2.2.2.2.2.2.1 _ v (fun _ i => ((q _).mp (x.1 _ i)).1)
  have r₀ := (w.pick.1.cuts _ _ j₀ r).1
  obtain ⟨_,u⟩ := V.cut R (V.env B) (fun s => V.mem (s 0) (s 1)) (by int16410)
  obtain ⟨_,t,o⟩ := obtain_old w.pick.1.c w.high.transitive ciInter m (push R (V.env B))
    (in_push _ (fun _ => b) r₀) ⟨_,w.high.subset (w.pick.1.c.hull.inside _ r₀)
      (fun _ i => ((u _).mp i).1),u⟩
  refine ⟨_,t,⟨fun _ i => ((o _).mp i).1,?_⟩,fun _ i => z _ ((o _).mp i).2⟩
  intro p d
  obtain ⟨p₀,p₁⟩ := (r _).mp d
  obtain ⟨y,i,k'⟩ := (full_demand it a₀ q l x).2 _ p₀
  obtain ⟨y₀,e,e₀,k₀⟩ := (l _).mp i
  obtain ⟨n,h⟩ := prefix_exists V y J
  obtain ⟨n₀,_,n₁,_⟩ := it.projections.restrict _ j _ _ y₀ h
  obtain ⟨e₁,e₂⟩ := (r _).mp (cut_inside q r sub _ (x.1 _ e₀))
  exact ⟨n,(o _).mpr ⟨(r _).mpr ⟨n₀,prefix_early h⟩,
    (l _).mpr ⟨n₀,e,e₀,n₁ e e₁ e₂ k₀⟩⟩,n₁ p p₀ p₁ k'⟩

end IU13B2.Dyadic.InternalTree.Loom
