import RelayShelfVotes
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

structure freePrefix (V : ZFCModel.{0}) (U P L : V.obj) (l : List Formula) : Prop where
  small : Count V U
  trans : V.isTrans U
  omega : V.mem V.omega U
  carrier : V.mem P U
  edges : V.mem L U
  order : OrderOn V P L
  labels : ∀ θ ∈ labelLaws, Sat V U (V.env V.omega) θ
  universal : ∀ Y B, forcingPair V U Y P L B → ∀ θ ∈ l, Sat V Y
    (push B (push V.omega (V.env V.omega))) θ

theorem InnerHull.laws (h : InnerHull V l X A U f)
    (b : ∀ θ ∈ labelLaws, θ ∈ l) : ∀ θ ∈ labelLaws, Sat V U (V.env V.omega) θ := by
  intro θ i
  have v := (h.sat (r₀ := V.env V.omega) (b θ i) (fun _ => h.c.hull.nat)).mpr
    (labelLaws.true_in V _ θ i)
  change Sat V U (V.env (V.app f V.omega)) θ at v
  rwa [h.c.omega] at v

theorem InnerHull.at_prefix [Countable V.obj]
    (h : InnerHull V (ownDense :: requestNames V ((needList V forms).choose ++ l)) X A U f)
    (b : ∀ θ ∈ labelLaws, θ ∈ l) (d : universalVotes V forms A) (u : acceptedLaws forms)
    (p : V.mem M.carrier A) (q : V.mem M.edges A) :
    freePrefix V U (V.app f M.carrier) (V.app f M.edges) forms := by
  have ω := (h.c.maps.1.2 _ h.c.hull.nat).1
  rw [h.c.omega] at ω
  refine ⟨h.c.count,h.c.transitive,ω,(h.c.maps.1.2 _ p).1,(h.c.maps.1.2 _ q).1,
    own_order h.c p q (graph_order M),h.laws ?_,?_⟩
  · exact fun _ i => List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_right _ (b _ i)))
  intro Y B w θ i
  obtain ⟨Y',t⟩ := h.switch p q w.generic
  obtain ⟨⟨N,m,k⟩,a,j,n⟩ := d.2 _ p
  have eq := entireRange.unique w.values (t.pair m k).values
  subst Y'
  have g := t.sampled_iff (r₀ := V.env V.omega) (s := V.env a) i k m n j (fun _ => n)
    (fun _ => h.c.hull.nat) (fun _ => j)
  have x := t.elect.from_generic (in_push _ (in_push (V.env a) (fun _ => j) j) m) (d.1 _ i)
    (fun {_} g => u (extension M g) _ _ i)
  have y := g.mpr x
  change Sat V Y (push B (push V.omega (V.env (V.app f V.omega)))) θ at y
  rwa [h.c.omega] at y

end IU13B2.Dyadic.InternalTree.Loom
