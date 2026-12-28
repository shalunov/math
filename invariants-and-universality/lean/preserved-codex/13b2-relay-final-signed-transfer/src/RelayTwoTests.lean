import RelayDouble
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

theorem two_support_tests
    (sys : System V P L T D₀ φ ψ) (o : V.Ordinal J) (t : V.sub J V.omegaTwo)
    (lim : NoLast V J) (r : Cut V P J R)
    (w : Reindex V P L k χ H A U f D forms) (j : V.mem J A) (z : V.mem R A)
    (l : ∀ φ ∈ priorRequests, φ ∈ forms)
    (p₀ : V.mem p A) (p₁ : V.mem p R) (q₀ : V.mem q A) (q₁ : V.mem q R) :
    ∃ X, V.mem X A ∧ DenseOn V R L X ∧ doubleFork V J R L p q X := by
  have c := w.pick.1.c
  have y := w.pick.1.oldOrder
  have k (p) (n : V.mem p A) (i : V.mem p R) (u) (m : V.mem u R) :
      ∃ x, V.mem x R ∧ V.atPair L x u ∧ saysYes V J R L p x := by
    obtain ⟨_,_,b⟩ := old_support_fork c w.high (fun _ a => l _ (List.mem_append_left _ a)) j z y n
    obtain ⟨_,a,v⟩ := (support_fork_dense sys o t lim r i b).2 _ m
    exact ⟨_,((b _).mp a).1,v,((b _).mp a).2⟩
  obtain ⟨X,m,d⟩ := old_double c w.high (fun _ a => l _ (List.mem_append_right _ a))
    j z y p₀ q₀
  have b := cut_order sys.iter.orderOn r
  refine ⟨X,m,⟨fun _ i => ((d _).mp i).1,?_⟩,d⟩
  intro u i
  obtain ⟨x,h,a,n⟩ := k _ p₀ p₁ _ i
  obtain ⟨v,u₀,e,g⟩ := k _ q₀ q₁ _ h
  refine ⟨_,(d _).mpr ⟨u₀,?_,g⟩,b.transitive _ _ _ u₀ h i e a⟩
  rcases n with d|⟨_,s,_,m,_,l,f,w,t,p⟩
  · exact .inl (b.transitive _ _ _ u₀ h p₁ e d)
  refine .inr ⟨_,s,_,m,_,l,f,w,t,?_⟩
  rintro ⟨_,k,q,r⟩
  exact p ⟨_,k,b.transitive _ _ _ k u₀ h q e,r⟩

end IU13B2.Dyadic.InternalTree.Loom
