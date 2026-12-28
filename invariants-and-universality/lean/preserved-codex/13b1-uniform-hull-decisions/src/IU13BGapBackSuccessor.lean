import IU13BGapBackLimit

namespace IU13B1.Gap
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

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior


variable {α γ δ ι η ρ' : V.obj}

variable (it : Iteration V P L T D) (ct : Cut V P t J)
    (nx : Next (Cross.graph (cut_order it.orderOn ct)) A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)

    (sp : Spine V A a d W t j)
local notation "Nₛ" => Cross.graph (cut_order it.orderOn ct)
variable (bk : ReadBack M (Cross.graph (cut_order it.orderOn ct)).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (z : Generic Ω Z)

include nx sp bk in
theorem back_successor (iw : V.mem i W) :
    let k := V.app j i
    let R := extension M z
    let e := checkInclusion M z
    ∃ I, InducedBelow M z (Nₛ).carrier A₁ t f₁ γ k I ∧
      ∀ p, V.mem p (Nₛ).carrier → V.mem p A₁ → early V p (V.succ k) →
      ∀ q, Bank13B2.Prefix V p k q →
      (z.mem (e.j (V.app f₁ p)) (z.name δ) ↔ z.mem (e.j (V.app f₁ q)) (z.name δ) ∧
        ∀ u, V.atPair p k u →
          Causal.Slot R (filterObj M z) R.omega (e.j i) I (e.j (V.app f₁ u))) := by
  intro k R e
  have kt := (sp.onto.1.2 _ iw).1
  obtain ⟨I,b,dig⟩ := back_vote bk nx.data.collapse z kt
  rw [bk.rev.index _ iw] at dig
  refine ⟨I,b,?_⟩
  intro p hp pa end' q pr
  obtain ⟨hq,qa⟩ := restricted_back it ct nx sp hp pa kt pr
  have packet := short_packet it ct nx hp pa
  rw [member_back bk nx.data.collapse z pa,member_back bk nx.data.collapse z qa]
  constructor
  · intro h
    have all := (pass_iff e).mp h.2.2
    exact ⟨⟨qa,hq,(pass_iff e).mpr
      (fun x u xt z' => all _ _ xt ((restrict_pair pr _ _).mp z').1)⟩,
      fun u entry => (dig _ (packet.location _ _ entry).2.2).mp (all k u kt entry)⟩
  rintro ⟨rq,test⟩
  refine ⟨pa,hp,(pass_iff e).mpr ?_⟩
  intro x u xt w
  rcases (V.mem_succ _ _).mp (end' x ⟨_,w⟩) with l|rfl
  · exact (pass_iff e).mp rq.2.2 _ _ xt ((restrict_pair pr _ _).mpr ⟨w,l⟩)
  exact (dig _ (packet.location _ _ w).2.2).mpr (test _ w)

end IU13B1.Gap
