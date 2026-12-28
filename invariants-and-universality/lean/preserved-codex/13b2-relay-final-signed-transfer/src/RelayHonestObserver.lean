import RelayHonestExtension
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

theorem InnerHull.feeds (h : InnerHull V l X A U f)
    (m : (ciFeed 0 1 2 3 4).choose ∈ l)
    (b : V.mem B A) (v : V.mem a A) (w : V.mem n A) (i : V.mem p A) (j : V.mem q A) :
    Wire V (V.app f B) (V.app f a) (V.app f n) (V.app f p) (V.app f q) ↔
      Wire V B a n p q := by
  let s := push B (push a (push n (push p (V.env q))))
  have d : ∀ k, V.mem (s k) A :=
    in_push _ (in_push _ (in_push _ (in_push (V.env q) (fun _ => j) i) w) v) b
  have k : finiteSlots (V.env q) := ⟨[q],fun _ => List.mem_cons_self⟩
  have t := (((k.prepend p).prepend n).prepend a).prepend B
  have u := ciFeed 0 1 2 3 4
  exact ((u.choose_spec V U h.c.transitive _ (fun k => (h.c.maps.1.2 _ (d k)).1)).symm.trans
    (h.sat m d)).trans (finiteSlots.full u t)

theorem InnerHull.observed (h : InnerHull V l X A U f)
    (m : (ciFeed 0 1 2 3 4).choose ∈ l) (o : V.mem B A)
    (s : V.sub S A) (t : V.isTrans S) (j : V.mem a S) (i : V.mem n V.omega) :
    observedBits V (V.app f B) (ownFilter V A f G) a n ↔
      observedBits V B (Reading.Trace V A G) a n := by
  have y (p q) (u : V.mem p A) (v : V.mem q A) :
      Wire V (V.app f B) a n (V.app f p) (V.app f q) ↔ Wire V B a n p q := by
    have z := h.feeds m o (s _ j) (h.c.hull.digits _ i) u v
    rwa [Collapse.identity_below h.c t s (s _ j) (t _ j),h.c.digit i] at z
  constructor
  · rintro ⟨_,⟨p,b,p',rfl⟩,_,⟨q,c,q',rfl⟩,v⟩
    exact ⟨p,⟨b,p'⟩,q,⟨c,q'⟩,(y _ _ b c).mp v⟩
  rintro ⟨p,⟨b,p'⟩,q,⟨c,q'⟩,v⟩
  exact ⟨_,⟨p,b,p',rfl⟩,_,⟨q,c,q',rfl⟩,(y _ _ b c).mpr v⟩

theorem InnerHull.active (h : InnerHull V l X A U f)
    (m : (ciFeed 0 1 2 3 4).choose ∈ l) (o : V.mem B A)
    (s : V.sub S A) (t : V.isTrans S) (j : V.mem a S) (i : V.mem n V.omega)
    (c : catchesBits V A) (r : V.mem M.carrier A) (r' : V.mem M.edges A)
    (g : Generic O G) (b : Reading.Hits V M.carrier M.edges A G)
    {F : (extension M g).obj} (w : Visible (checkInclusion M g) F (ownFilter V A f G)) :
    let e := checkInclusion M g
    let E := extension M g
    ByWitness E (e.j (V.app f B)) F (e.j a) (e.j n) ↔
      ByWitness E (e.j B) (filterObj M g) (e.j a) (e.j n) := by
  intro e E
  have k : Visible e (filterObj M g) G := filter_mem M g
  exact (visible_bits e w).trans ((h.observed m o s t j i).trans
    ((c.observe r r' o (s _ j) (h.c.hull.digits _ i) g b).symm.trans (visible_bits e k).symm))

end IU13B2.Dyadic.InternalTree.Loom
