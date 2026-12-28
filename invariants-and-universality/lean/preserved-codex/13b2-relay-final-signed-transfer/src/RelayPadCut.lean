import RelayPadChallenge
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

variable {r : GraphReader V} {σ : Fin 24 → V.obj}
variable {sys : System V P L T D₀ φ ψ} {c₀ : Cut V P J Q}
variable {N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))}

theorem enabledCell.project (h : enabledCell V N'.carrier N'.edges X B g i n) :
    enabledCell V Q L X B g i n := by
  obtain ⟨a,u,v,p,x,q,y,d,t,m,k,l⟩ := h
  exact ⟨a,u,v,p,(N'.valid _).mp x,q,(N'.valid _).mp y,d,t,(N'.valid _).mp m,
    ((N'.edge _ _).mp k).2.2,((N'.edge _ _).mp l).2.2⟩

theorem agreesOn.exposed [Countable V.obj]
    (a : agreesOn V fullQueries S U N'.carrier N'.edges B R (refArgs V r π z) (readWindow σ))
    (u : exposedTape sys c₀ N' r) (d : hardware V J r) (v : readsGraph N' r Q₀ R₀ p q τ)
    (j : V.mem J V.omegaTwo) (h : alphabet V J S) (m : ∀ x ∈ stored V r, V.mem x S)
    (t : V.isTrans U) (p₀ : V.mem B U) (q₀ : V.mem R U)
    (w : ∀ n, V.mem (readWindow σ n) U) (k : V.sub S U) :
    matchedObserver V J B R (readWindow σ 3) r (readerOf V (readWindow σ) 8) := by
  have am := a.reduce (l := machineQueries) (by intro θ i; simp [fullQueries,signalQueries,i])
  have o := h.transitive _ h.omega
  refine ⟨am.network h m t p₀ q₀ w k,?_,?_,?_⟩
  · intro i n
    obtain ⟨_,l,_⟩ := d.listing
    exact (a.extendedQuery t p₀ q₀ w k (ciHas 27 0) List.mem_cons_self (fun _ => i)
      (fun _ => o _ n)).mpr ⟨_,(l.2 _ n).2⟩
  · intro x i
    exact (a (fun _ => x) (fun _ => h.transitive _ h.length _ i) (.mem 0 10)
      (by simp [fullQueries,signalQueries])).mpr (V.laws.omegaTwo_spec.1.1.1 _ j _ i)
  intro i x n b e₀ y l b₀
  apply u.disabled d v e₀ l y
  apply enabledCell.project (sys := sys) (c₀ := c₀) (N' := N')
  exact (a.extendedQuery t p₀ q₀ w k ciEnabled (by simp [fullQueries,signalQueries])
    _ (five_valid (J := fun x => V.mem x S) (o _ b) (o _ l) h.omega h.omega h.omega)).mp b₀

theorem exposedTape.off (u : exposedTape sys c₀ N' r) (v : readsGraph N' r Q₀ R₀ p q τ)
    (g₀ : Generic (internalOrder (cut_order sys.iter.orderOn c₀)) G) :
    let e := checkInclusion N' g₀
    let E := extension N' g₀
    ∀ x n, E.mem n E.omega → E.mem x (e.j V.omegaTwo) → ¬ E.mem x (e.j J) →
      ¬ByWitness E (e.j r.observer) (filterObj N' g₀) x n := by
  intro e E x n w i y h
  obtain ⟨a,m,rfl⟩ := (e.members _ _).mp i
  obtain ⟨_,k⟩ := (v.2.2 g₀).2.1
  obtain ⟨_,f,_,b,_⟩ := u g₀ _ k
  have z := (f.2 _ i _).mpr ⟨w,h⟩
  rw [b _ m (fun j => y ((e.mem _ _).mpr j))] at z
  exact E.laws.empty_spec _ z

end IU13B2.Dyadic.InternalTree.Loom
