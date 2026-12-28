import IU13BPrefixTicket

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


def options (V : ZFCModel.{0}) (T : V.obj) := V.sUnion (V.sUnion (V.sUnion (V.sUnion T)))

theorem Ticket.row (sys : System V P L T D φ ψ)
    (t : Ticket V φ P L T D V.omega V.empty E W f j d K i m v w) :
    Construction.Row V T m V.empty w := by
  obtain ⟨Q,S,N,R,H,ct,e,_,z,h,_⟩ := t
  have hp := blank_at sys.iter ct
  let M : Presentation (internalOrder (cut_order sys.iter.orderOn ct)) := ⟨Q,S,fun _ => Iff.rfl,e⟩
  have b : Belongs V S V.empty w N :=
    (interpret_iff M (.mem 0 1) (push w (V.env N)) hp).mpr ⟨w,⟨_,self hp,h⟩,.same _ _⟩
  exact (z.1 _ _).mpr ⟨hp,kid.mpr (child_mem h),b⟩

theorem Ticket.bounded (sys : System V P L T D φ ψ)
    (t : Ticket V φ P L T D V.omega V.empty E W f j d K i m v w) :
    V.mem w (options V T) :=
  second_bound (show V.atPair (V.sUnion (V.sUnion T)) m w from second_bound (t.row sys))

theorem from_blank (it : Iteration V P L T D) (q₀ : graphCS V q)
    (h : ∀ i v, V.atPair q i v → Construction.Row V T i V.empty v) : V.mem q P := by
  obtain ⟨B,l⟩ := V.cut V.omegaTwo (push q (V.env T))
    (fun s => ∃ v, V.atPair (s 1) (s 0) v ∧ ¬allows V (s 2) (s 1) (s 0) v)
    (by unfold allows Bank13B2.Prefix; int16410)
  change ∀ i, V.mem i B ↔ V.mem i V.omegaTwo ∧ ∃ v, V.atPair q i v ∧ ¬allows V T q i v at l
  refine (it.conditions q).mpr ⟨q₀,?_⟩
  intro i v y
  by_contra no
  obtain ⟨A,s,_,a⟩ := q₀.2.2
  obtain ⟨m,b,r⟩ := V.laws.foundation _ (nonempty_set ((l _).mpr ⟨s _ (a _ ⟨_,y⟩),_,y,no⟩))
  obtain ⟨hm,u,w,z⟩ := (l _).mp b
  obtain ⟨p,b'⟩ := prefix_exists V q m
  have k := allowed_prefix b' (ord_mem V.laws.omegaTwo_spec.1.1 hm) q₀ (fun x v g hx =>
    Classical.byContradiction fun d => r _ hx ((l _).mpr
      ⟨V.laws.omegaTwo_spec.1.1.1 _ hm _ hx,_,g,d⟩)) it
  have edge := (it.order _ _ k (blank it)).mpr (fun _ _ z' => (V.laws.empty_spec _ z').elim)
  have e₀ : early V V.empty m := by rintro _ ⟨_,u⟩; exact (V.laws.empty_spec _ u).elim
  exact z ⟨p,_,b',rfl,it.strengthen _ _ _ _ hm (blank it) k e₀ (prefix_early b') edge (h _ _ w)⟩

end IU13B1.Causal
