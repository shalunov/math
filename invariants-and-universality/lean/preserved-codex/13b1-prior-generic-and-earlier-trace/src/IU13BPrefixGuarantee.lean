import IU13BPrefixCondition

namespace IU13B1.Causal
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {N : V.obj} {α γ Λ : V.obj} {φ₀ ψ₀ : Formula}

open IU11121.Forcing.Syntax
variable {F' o' i' j' v' d' E₀ K₀ : V.obj}

variable {W' K' : V.obj}

variable (s' : Cross.Stage V P L T D Q R m)
    (g : Generic (internalOrder s'.it.orderOn) G)
    (A' : Stock (s'.world g))


theorem in_blank (it : Iteration V P L T D) (ct : Cut V P m Q)
    (g : Generic (internalOrder (cut_order it.orderOn ct)) G) :
    V.empty ∈ G := by
  obtain ⟨u,h⟩ := g.nonempty
  have l : V.mem u Q := g.valid _ h
  exact g.weaker _ h _ ⟨l,blank_at it ct,(it.order _ _ ((ct _).mp l).1 (blank it)).mpr
    fun _ _ z => (V.laws.empty_spec _ z).elim⟩

theorem Ticket.guarantee (sys : System V P L T D φ ψ)
    (tk : Ticket V φ P L T D V.omega V.empty E W f j d K i m v w)
    {I : (s'.world g).obj} (d' : Desk s'.site (s'.before g) E W f j d K i I) :
    let z := interpret (s'.world g) I ((checkInclusion s'.site (s'.before g)).j v)
    Triple A' z → (s'.before g).name w = z := by
  intro z a'
  obtain ⟨Q₁,S,N,_,H,c,e,l,_,_,b'⟩ := tk
  have eq := V.laws.ext Q₁ Q (fun x => (c _).trans (s'.left _).symm)
  subst Q₁
  let M : Presentation (internalOrder (cut_order s'.it.orderOn s'.left)) :=
    ⟨Q,S,fun _ => Iff.rfl,e⟩
  let b := s'.before g
  obtain ⟨J⟩ := triple_presentation A'
  have same : Q = s'.site.carrier := V.laws.ext _ _ fun p => (s'.site.valid p).symm
  have q : b.name N = J.carrier := by
    apply pooled M b l
    intro o u _ ao au v'
    apply SyntaxAll.value M b v' J.carrier
    intro y
    let B := s'.world g
    refine (sys.firstCode B (b.name ∘ Arg V y o u)).trans ?_
    change CutOut B (Condition B) (b.name y) (b.name o) (b.name u) ↔ b.name y = J.carrier
    change Checked V Q V.omega o at ao
    change Checked V Q V.empty u at au
    rw [same] at ao au
    rw [nat_name s'.site b ao,zero_name s'.site b au]
    have t (x) := (J.valid x).trans (condition A').symm
    exact (cutoff (V := B) (D := Condition B) (x := b.name y)).trans
      ⟨fun a => B.laws.ext _ _ (fun x => (a _).trans (t x).symm),fun a x => by rw [a]; exact t x⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,chk,yes⟩ := b'
  rw [same] at chk
  have y := (assertion (N := N) (w := w) s'.site b chk).mp
    ((satisfaction M b _ _).mpr ⟨_,in_blank s'.it s'.left b,yes⟩)
  have h : b.mem z (b.name N) := by
    rw [q]
    exact (J.valid _).mpr a'
  exact y _ d' h

end IU13B1.Causal
