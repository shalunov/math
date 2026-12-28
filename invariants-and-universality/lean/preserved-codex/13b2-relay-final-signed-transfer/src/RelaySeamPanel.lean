import RelaySeamLimit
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

variable {sys : System V P L T D₀ φ ψ} {c₀ : Cut V P J Q}
variable {N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))}
variable {σ : Fin 24 → V.obj} {r : GraphReader V}

theorem agreesOn.form (a : agreesOn V forms S U P L B R (refArgs V r π z) r₀)
    (t : V.isTrans U) (p : V.mem B U) (q : V.mem R U)
    (w : ∀ n, V.mem (r₀ n) U) (k : V.sub S U)
    {F : (V : ZFCModel.{0}) → (Nat → V.obj) → Prop}
    (j : codesIn (fun V _ r => F V r)) (i : j.choose ∈ forms)
    (m : V.mem x S) :
    F V (entryLine (fun _ => x) B R r₀) ↔
    F V (entryLine (fun _ => x) P L (refArgs V r π z)) := by
  let u : Fin 5 → V.obj := fun _ => x
  have b := entryLine.valid (u := u) (J := fun x => V.mem x U) (fun _ => k _ m) p q w
  exact ((j.choose_spec _ _ t _ b).symm.trans (a u (fun _ => m) _ i)).trans
    (finiteSlots.full j (probeSlots _ _ _ _ _ _))

noncomputable def seamQueries :=
  (ciNarrower 0 5 6).choose :: (ciClosedEdge 5 6 0).choose :: (ciMem 0 5).choose :: fullQueries

structure RestrictionBook (V : ZFCModel.{0}) (U J B R : V.obj) : Prop where
  blank : V.mem V.empty B
  project : narrower V J B R
  limits : ∀ i, V.mem i J ∨ i = J → closedEdge V B R i
  law : OrderOn V B R
  slices : certifiedSlices V U B R J

theorem candidate_book (N : Presentation (internalOrder (cut_order sys.iter.orderOn c₀)))
    (j : V.mem J V.omegaTwo) (o : V.mem V.empty J) (h : alphabet V J S)
    (b : finiteProbe V l z x y β U Y B R F r₀) (k : V.sub S U)
    (a : agreesOn V seamQueries S U N.carrier N.edges B R (refArgs V r π z) r₀)
    (d : certifiedSlices V U B R J) : RestrictionBook V U J B R := by
  have u := b.pair
  have i₀ := h.transitive _ h.length _ o
  have eq := a.form u.ground u.carrier u.order b.enters k (ciMem 0 5)
    (by simp [seamQueries]) i₀
  have e := a.form u.ground u.carrier u.order b.enters k (ciNarrower 0 5 6)
    (by simp [seamQueries]) h.length
  refine ⟨eq.mpr ((N.valid _).mpr (blank_at sys.iter c₀)),e.mpr
    (site_shrinks (sys := sys) (c₀ := c₀) N j),?_,u.laws,d⟩
  intro i n
  have v : V.mem i S := n.elim (h.transitive _ h.length _) (fun l => Eq.mpr (congrArg (fun a => V.mem a S) l) h.length)
  have f := a.form u.ground u.carrier u.order b.enters k (ciClosedEdge 5 6 0)
    (by simp [seamQueries]) v
  have sub : V.sub i J := by
    rcases n with y|rfl
    · exact (ord_mem V.laws.omegaTwo_spec.1.1 j).1 _ y
    exact refl _
  exact f.mpr (site_closes (sys := sys) (c₀ := c₀) N j sub)

end IU13B2.Dyadic.InternalTree.Loom
