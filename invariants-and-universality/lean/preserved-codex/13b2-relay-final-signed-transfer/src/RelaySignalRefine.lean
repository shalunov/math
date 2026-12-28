import RelaySignalOffer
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

theorem trigger_refines (W : Stock V) (M : Presentation (tripleOrder W))
    (t : genuineTrigger V V.omega V.empty A U R L a f F p y)
    (d : Refines (tripleOrder W) x y) :
    genuineTrigger V V.omega V.empty A U R L a f F p x := by
  obtain ⟨_,_,_,m,n,_,_,j,k,b⟩ := (genuine_iff M).mp t
  exact (genuine_iff M).mpr ⟨_,_,_,m,n,_,_,j,k,
    (M.edge _ _).mpr (d.trans ((M.edge _ _).mp b))⟩

theorem signal_offer (c : Collapse V H A U f forms)
    {d : Cross.Stage V P L T D₀ X Y b} {N' K' J' C' : V.obj} (o : Mounted d N' K' J' C')
    (g : Generic (internalOrder d.it.orderOn) G)
    (h : oneSignal V A U R L a f τ X Y b B V.omega V.empty p t)
    (z : Rise.Restricted V L X B) (j : V.mem t Y)
    (k : q ∈ segment V G Y) (l : V.atPair L q t) (v : V.atPair q b i)
    (s : V.Rel U U S (oldSlot V A f R L a p)) :
    let e := checkInclusion d.site (d.before g)
    namesOffered (d.world g) (e.j U) (e.j S) ((d.before g).name τ) ((d.before g).name i) := by
  intro e
  let M : Presentation (internalOrder (cut_order d.it.orderOn d.left)) := ⟨X,B,fun _ => Iff.rfl,z⟩
  have same (x u : V.obj) (j : Checked V X x u) : Checked V d.site.carrier x u := by
    rw [Stage.site,graph_carrier]
    exact j
  have iff' (r : Nat → V.obj) {z} (v : V.mem z X) :
      Interpret V B r genuine_fo.choose z ↔ Interpret V d.site.edges r genuine_fo.choose z :=
    (IU11121.Extension.interpret_iff M _ _ v).trans (IU11121.Extension.interpret_iff d.site _ _ v).symm
  obtain ⟨W⟩ := stock_exists (d.world g)
  obtain ⟨M',_,_,tab,_⟩ := o.evaluated g W
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_,_,_,i',_,u,m,r,z₀,z₁,p',x⟩ := h
  have sub := cut_inside d.left d.right (fun _ i => (V.mem_succ _ _).mpr (.inl i))
  have gen := (meeting_iff _).mp (d.after g)
  have y := gen.weak _ _ k j l
  obtain ⟨_,a',r'⟩ := d.active_le g W tab (gen.weak _ _ y u z₀) k
    (d.it.transitive _ _ _ ((d.right _).mp k.2).1 ((d.right _).mp j).1 ((d.right _).mp u).1 l z₀) r
  rw [Rise.functional d k.2 a' v] at r'
  apply trigger_offer (e := e) c s
  apply trigger_refines W M' _ r'
  exact (fire_test d.site (d.before g) (same _ _ h₁) (same _ _ h₂)
    (same _ _ h₃) (same _ _ h₄) (same _ _ h₅) (same _ _ h₆) (same _ _ h₇) (same _ _ h₈)
    (same _ _ p') i' τ).mpr ⟨_,⟨(gen.weak _ _ y (sub _ m) z₁).1,m⟩,(iff' _ m).mp x⟩

end IU13B2.Dyadic.InternalTree.Loom
