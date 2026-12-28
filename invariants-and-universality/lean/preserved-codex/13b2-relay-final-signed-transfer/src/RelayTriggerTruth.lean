import RelayTriggers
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

theorem triggered (c : Collapse V H A U f forms)
    {d : Cross.Stage V P L T D₀ X Y b}
    {N' K' J' C' : V.obj} (o : Mounted d N' K' J' C')
    (g : Generic (internalOrder d.it.orderOn) G)
    (v : Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) (ownFilter V A f I))
    (p₀ : V.mem p A) (p₁ : V.mem p R) (W : Stock (d.world g)) :
    let e := checkInclusion d.site (d.before g)
    let j := (d.before g).name
    p ∈ raisedFilter V A R L a I (d.world g) (localValue e (j τ) f) (d.active g W) ↔
      ∃ w ∈ segment V G Y, ∃ i, V.atPair w b i ∧
        trigger (d.world g) (e.j A) (e.j U) (e.j R) (e.j L) (e.j a) (e.j f)
          (j τ) (j N') (j K') (e.j p) (j i) := by
  intro e j
  obtain ⟨M,x,y,_,_,l,_⟩ := o.evaluated g W
  change j N' = M.carrier at x
  change j K' = M.edges at y
  rw [x,y,trigger_iff c v p₀ p₁ M l]
  constructor
  · rintro ⟨_,⟨_,k,_,h,r⟩,_,_,_,m,n,_,_,u,z,t⟩
    exact ⟨_,k,_,h,_,_,_,m,n,_,_,u,z,(M.edge _ _).mpr (r.trans ((M.edge _ _).mp t))⟩
  rintro ⟨_,k,_,h,t⟩
  have u := t.choose_spec.choose_spec.choose_spec.2.2.choose_spec.choose_spec.2.2
  exact ⟨_,⟨_,k,_,h,self ((M.edge _ _).mp u).1⟩,t⟩

theorem trigger_signature (M : Presentation O)
    (A U R L a f τ T K : V.obj) :
    ∃ θ : Formula, ∃ ρ : Nat → V.obj, ∀ {G}, ∀ g : Generic O G,
      ∀ p x, Checked V M.carrier p x → ∀ i, let e := checkInclusion M g
        trigger (extension M g) (e.j A) (e.j U) (e.j R) (e.j L) (e.j a) (e.j f)
          (g.name τ) (g.name T) (g.name K) (e.j p) (g.name i) ↔
          ∃ y ∈ G, Interpret V M.edges (push i (push x ρ)) θ y := by
  obtain ⟨A',a₁⟩ := labels_total V M.carrier A
  obtain ⟨U',u⟩ := labels_total V M.carrier U
  obtain ⟨R',r⟩ := labels_total V M.carrier R
  obtain ⟨L',l⟩ := labels_total V M.carrier L
  obtain ⟨a',m⟩ := labels_total V M.carrier a
  obtain ⟨f',n⟩ := labels_total V M.carrier f
  obtain ⟨θ,w⟩ := trigger_fo 2 3 4 5 6 7 8 9 10 1 0
  let ρ := push A' (push U' (push R' (push L' (push a' (push f' (push τ (push T (V.env K))))))))
  refine ⟨θ,ρ,?_⟩
  intro G g p x c i e
  have check (x y) (k : Checked V M.carrier x y) : e.j x = g.name y := check_eq M g k
  rw [check _ _ a₁,check _ _ u,check _ _ r,check _ _ l,check _ _ m,check _ _ n,check _ _ c]
  exact (w (extension M g) (g.name ∘ push i (push x ρ))).symm.trans (satisfaction M g _ _)

end IU13B2.Dyadic.InternalTree.Loom
