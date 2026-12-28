import RelayCodedCut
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

theorem fields_inside (h : V.isTrans H) (d : V.mem (Box V s m n w u v) H) :
    V.mem s H ∧ V.mem m H ∧ V.mem n H ∧ V.mem w H ∧ V.mem u H ∧ V.mem v H := by
  obtain ⟨a,b⟩ := Fragment.components h d
  obtain ⟨c,e⟩ := Fragment.components h b
  exact ⟨(Fragment.components h a).1,(Fragment.components h a).2,
    (Fragment.components h c).1,(Fragment.components h c).2,Fragment.components h e⟩

theorem ciBox (z s m n w u v : Nat) : codesIn (fun V _ r =>
    r z = Box V (r s) (r m) (r n) (r w) (r u) (r v)) := by
  apply ciChange (ciSome (ciSome (ciSome (ciSome (ciAnd (ciOrdered 3 (s+4) (m+4)) (ciAnd (ciOrdered 2 (n+4)
      (w+4)) (ciAnd (ciOrdered 1 (u+4) (v+4)) (ciAnd (ciOrdered 0 2 1) (ciOrdered (z+4) 3
      0)))))))))
  intro V H h r i
  change (∃ a, V.mem a H ∧ ∃ b, V.mem b H ∧ ∃ d, V.mem d H ∧ ∃ e, V.mem e H ∧
    a = V.ordered (r s) (r m) ∧ b = V.ordered (r n) (r w) ∧ d = V.ordered (r u) (r v) ∧
    e = V.ordered b d ∧ r z = V.ordered a e) ↔ _
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,l⟩
    exact l
  intro l
  obtain ⟨a,b⟩ := Fragment.components h ((congrArg (fun x => V.mem x H) l).mp (i z))
  obtain ⟨d,e⟩ := Fragment.components h b
  exact ⟨_,a,_,d,_,e,_,b,rfl,rfl,rfl,rfl,l⟩

theorem ciAt (b s m n w u v : Nat) : codesIn (fun V _ r =>
    InternalTree.At V (r b) (r s) (r m) (r n) (r w) (r u) (r v)) := by
  apply ciChange (ciSome (ciSome (ciAnd (ciEntry (b+2) 1 0) (ciBox 0 (s+2) (m+2) (n+2) (w+2) (u+2)
      (v+2)))))
  intro V H h r i
  constructor
  · exact fun ⟨_,_,_,_,l⟩ => ⟨_,_,l⟩
  rintro ⟨a,z,d,p⟩
  obtain ⟨x,y⟩ := Fragment.components h (h _ (i b) _ d)
  exact ⟨_,x,_,y,d,p⟩

end IU13B2.Dyadic.InternalTree.Loom
