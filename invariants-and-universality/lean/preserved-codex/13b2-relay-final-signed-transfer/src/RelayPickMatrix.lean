import RelayPickTrigger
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}


theorem separate_matrix (c : Collapse V U U U f [])
    {d : Cross.Stage V P L T D₀ X Y i} (o : Mounted d N₀ Y₀ U₀ S₀)
    (a₀ : V.sub A B) (b₀ : V.sub B U) (R τ : V.obj) :
    ∃ K, newRows d U B R f A τ K := by
  obtain ⟨θ,ρ,k⟩ := trigger_signature d.site U U A R i f τ N₀ Y₀
  obtain ⟨K,n⟩ := signal_graph V θ B A X Y L i d.site.carrier d.site.edges ρ
  have m : boundedRows V B Y K := n.1
  refine ⟨K,m,?_⟩
  intro G g I v W e j
  have t := (meeting_iff _).mp (d.after g)
  have sub := cut_inside d.left d.right (fun _ h => (V.mem_succ _ _).mpr (.inl h))
  ext p
  rw [← m.cut G]
  constructor
  · rintro ⟨x,q,h⟩
    have p₀ := (m.pair h).1
    obtain ⟨s,w,_,a,r,u,z,l,e₀,f₀,y,b⟩ := (n.2 _ _ p₀ q.2).mp h
    exact (separate_trigger (R := R) c o g v (b₀ _ p₀) s W).mpr
      ⟨_,t.weak _ _ q u e₀,_,l,(k (d.before g) p r y a).mpr
        ⟨_,⟨(t.weak _ _ q (sub _ z) f₀).1,z⟩,b⟩⟩
  intro h
  have p₀ := a₀ _ h.2.1
  obtain ⟨w,u,r,l,t'⟩ := (separate_trigger (R := R) c o g v (b₀ _ p₀) h.2.1 W).mp h
  obtain ⟨x,y⟩ := labels_total V d.site.carrier p
  obtain ⟨a,z,b⟩ := (k (d.before g) p x y r).mp t'
  obtain ⟨_,t₀,e₀,f₀⟩ := t.directed _ _ u ⟨z.1,sub _ z.2⟩
  exact ⟨_,t₀,(n.2 _ _ p₀ t₀.2).mpr ⟨h.2.1,_,_,_,_,u.2,z.2,l,e₀,f₀,y,b⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
