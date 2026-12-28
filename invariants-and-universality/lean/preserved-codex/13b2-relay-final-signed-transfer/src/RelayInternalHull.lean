import RelayInternalScope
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

structure InnerHull (V : ZFCModel.{0}) (l : List Formula) (X A U f : V.obj) : Prop where
  transitive : V.isTrans X
  c : Collapse V X A U f []
  honest : Honest V l A

theorem internal_hull (l : List Formula) (m : Count V S) (params : List V.obj) :
    ∃ X A U f, InnerHull V l X A U f ∧ V.sub S A ∧ ∀ x ∈ params, V.mem x A := by
  let D := dataSet V S params
  obtain ⟨X,p,w⟩ := reflects_pool V (l.flatMap universalParts) D
  obtain ⟨_,_,H,B,t,h,y,k,_⟩ := generated (l.map scopedFormula) [X] (data_count params m)
  have xx := k X (by simp)
  obtain ⟨A,a⟩ := V.cut B (V.env X) (fun s => V.mem (s 0) (s 1)) (ZFCModel.D.atom V 0 1)
  change ∀ x, V.mem x A ↔ V.mem x B ∧ V.mem x X at a
  have ab : V.sub A B := fun _ b => ((a _).mp b).1
  have ax : V.sub A X := fun _ b => ((a _).mp b).2
  have sub : V.sub D A := fun _ i => (a _).mpr ⟨y _ i,p _ i⟩
  have z : Hull V X A [] := by
    refine ⟨ax,ZFCModel.trans (sub_bound ab) h.count,sub _ ((data_iff _).mpr (.inr (.inl rfl))),
      ?_,?_,?_,fun _ g => (List.not_mem_nil g).elim⟩
    · intro x y i j
      exact (a _).mpr ⟨h.pairs _ _ (ab _ i) (ab _ j),w.2.1 _ _ (ax _ i) (ax _ j)⟩
    · intro x i c y j
      exact (a _).mpr ⟨h.elements _ (ab _ i) c _ j,w.1 _ (ax _ i) _ j⟩
    intro x y i j d
    apply h.ext _ _ (ab _ i) (ab _ j)
    intro u v
    exact ⟨fun e => (d u ((a _).mpr ⟨v,w.1 _ (ax _ i) _ e⟩)).mp e,
      fun e => (d u ((a _).mpr ⟨v,w.1 _ (ax _ j) _ e⟩)).mpr e⟩
  obtain ⟨C,U,f,g⟩ := Fragment.graph V A
  have e := g.total
  subst C
  exact ⟨X,A,U,f,⟨w.1,⟨z,g⟩,restrict_honest h t.transitive xx w a⟩,
    fun _ i => sub _ ((data_iff _).mpr (.inl i)),
    fun _ i => sub _ ((data_iff _).mpr (.inr (.inr i)))⟩

theorem InnerHull.sat (h : InnerHull V l X A U f) (i : φ ∈ l)
    (b : ∀ j, V.mem (r₀ j) A) :
    Sat V U (fun j => V.app f (r₀ j)) φ ↔ φ.holds V.mem r₀ :=
  (h.c.preserves φ r₀ b).trans (h.honest φ i r₀ b)

end IU13B2.Dyadic.InternalTree.Loom
