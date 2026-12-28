import RelayAdvanceTrans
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

theorem agenda_hit (it : Iteration V P L T D₀)
    (v : Rise.Ready V P L A) (h : V.mem a V.omegaTwo) (i : V.mem a A)
    (l : Cut V P a Q) (m : V.mem p P) (u : V.mem p A) (x₀ : V.mem B A)
    (d : DenseOn V P L B) (g : LocalFilter V Q L A I)
    (k : ∀ x, Bank13B2.Prefix V p a x → x ∈ I) :
    ∃ r, V.mem r A ∧ V.mem r B ∧ V.atPair L r p ∧ ∃ y, Bank13B2.Prefix V r a y ∧ y ∈ I := by
  obtain ⟨X,z,c,t⟩ := v.2.2.2.2.2.2.2.2.1 _ _ _ i u x₀ d.1
  obtain ⟨s,s₀,s₁,s₂⟩ := g.meets _ z (projected_dense it h l m d c)
  obtain ⟨x,w⟩ := prefix_exists V p a
  obtain ⟨b,n,q,j⟩ := g.directed _ s₀ _ (k _ w)
  obtain ⟨_,j₀,j₁,j₂⟩ := past it m h l w (g.inside _ n).2 j
  have a₀ := ((l _).mp (g.inside _ n).2).1
  have s₃ := ((l _).mp (g.inside _ s₀).2).1
  have b' : Bank13B2.common V P L s p :=
    ⟨_,j₀,it.transitive _ _ _ j₀ a₀ s₃ j₂ q,j₁⟩
  obtain ⟨r,e,f,rp,y,b,y'⟩ := t _ s₁ (((c _).mp s₂).2.2.resolve_right (fun no => no b'))
  exact ⟨r,e,f,rp,_,b,g.weak _ s₀ _ (v.2.2.2.2.2.1 _ _ _ e i b)
    ((l _).mpr ⟨(it.projections.restrict _ h _ _ (d.1 _ f) b).1,prefix_early b⟩) y'⟩

def ballot (V : ZFCModel.{0}) (A B L a F N u r : V.obj) :=
  V.mem r A ∧ V.mem r B ∧ ∃ p x t y, V.atPair F p t ∧ V.atPair L u t ∧ V.atPair L r p ∧
    Bank13B2.Prefix V r a x ∧ V.atPair N x y ∧ V.atPair L u y

theorem ballot_rel (V : ZFCModel.{0}) (A B L a F N X : V.obj) :
    ∃ Z, V.Rel X A Z (ballot V A B L a F N) := by
  obtain ⟨Z,j⟩ := V.relate X A (push A (push B (push L (push a (push F (V.env N))))))
    (fun s => ballot V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold ballot Bank13B2.Prefix; int16410)
  exact ⟨Z,j⟩

end IU13B2.Dyadic.InternalTree.Loom
