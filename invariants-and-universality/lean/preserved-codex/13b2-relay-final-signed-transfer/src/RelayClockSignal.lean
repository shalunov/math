import RelayClockFire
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

theorem signal_correct (c : Collapse V H A U f forms)
    {d : Cross.Stage V P L T D₀ X Y b}
    {N' K' J' C' : V.obj} (o : Mounted d N' K' J' C')
    (e : Rise.Restricted V L X B)
    (h : V.Rel A Y N (oneSignal V A U R L a f τ X Y b B V.omega V.empty)) :
    successorRows c d R a τ N := by
  let M : Presentation (internalOrder (cut_order d.it.orderOn d.left)) := ⟨X,B,fun _ => Iff.rfl,e⟩
  have same (x u : V.obj) (j : Checked V X x u) : Checked V d.site.carrier x u := by
    rw [Stage.site,graph_carrier]
    exact j
  have iff' (r : Nat → V.obj) {z} (v : V.mem z X) :
      Interpret V B r genuine_fo.choose z ↔ Interpret V d.site.edges r genuine_fo.choose z :=
    (IU11121.Extension.interpret_iff M _ _ v).trans (IU11121.Extension.interpret_iff d.site _ _ v).symm
  intro G g I v W p m j b'
  have r := (meeting_iff _).mp (d.after g)
  have sub := cut_inside d.left d.right (fun _ i => (V.mem_succ _ _).mpr (.inl i))
  constructor
  · intro l
    have q : V.mem p R := l.2.1
    obtain ⟨w,u,i,t,k⟩ := (pure_trigger (a := a) c o g v m q W).mp l
    obtain ⟨_,h₁⟩ := labels_total V X A
    obtain ⟨_,h₂⟩ := labels_total V X U
    obtain ⟨_,h₃⟩ := labels_total V X R
    obtain ⟨_,h₄⟩ := labels_total V X L
    obtain ⟨_,h₅⟩ := labels_total V X a
    obtain ⟨_,h₆⟩ := labels_total V X f
    obtain ⟨_,h₇⟩ := labels_total V X V.omega
    obtain ⟨_,h₈⟩ := labels_total V X V.empty
    obtain ⟨_,p'⟩ := labels_total V X p
    obtain ⟨_,z₀,z⟩ := (fire_test d.site (d.before g) (same _ _ h₁) (same _ _ h₂)
      (same _ _ h₃) (same _ _ h₄) (same _ _ h₅) (same _ _ h₆) (same _ _ h₇) (same _ _ h₈)
      (same _ _ p') i τ).mp k
    obtain ⟨_,t₀,e₀,f₀⟩ := r.directed _ _ u ⟨z₀.1,sub _ z₀.2⟩
    exact ⟨_,t₀,(h.2 _ _ m t₀.2).mpr ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,q,_,_,_,_,
      u.2,z₀.2,t,e₀,f₀,p',(iff' _ z₀.2).mpr z⟩⟩
  rintro ⟨_,t,i⟩
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,q,_,_,i,_,u,z,k,e₀,f₀,p',x⟩ :=
    (h.2 _ _ m t.2).mp i
  exact (pure_trigger (a := a) c o g v m q W).mpr
    ⟨_,r.weak _ _ t u e₀,_,k,(fire_test d.site (d.before g) (same _ _ h₁) (same _ _ h₂)
      (same _ _ h₃) (same _ _ h₄) (same _ _ h₅) (same _ _ h₆) (same _ _ h₇) (same _ _ h₈)
      (same _ _ p') i τ).mpr ⟨_,⟨(r.weak _ _ t (sub _ z) f₀).1,z⟩,(iff' _ z).mp x⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
