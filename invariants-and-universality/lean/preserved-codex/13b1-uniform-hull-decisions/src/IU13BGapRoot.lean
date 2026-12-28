import IU13BGapHistory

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

variable {A₀ : Stock V}
variable (s' : Cross.Stage V P L T D Q R V.empty) (m' : Mounted s' X' Y' E' H')

include nx sp bk in
theorem inverse_root (ci : Cut V P V.empty Q) (aq : V.mem Q A₁)
    (sa : V.mem a W)
    (stock : Supplies M A₀ I a) (wd : Verdict M z a)
    (pr : ∀ q, V.mem q I ↔ q ∈ Z ∧ early V q a)
    (read : ∀ x, V.mem x M.carrier → early V x (V.succ a) →
      (x ∈ Z ↔ ∀ u, V.atPair x a u → interpret V I u ∈ G))
    (locked' : Locked V (Nₛ).carrier Q A₁ f₁ V.empty)
    (ty : ∀ p, V.mem p (Nₛ).carrier → early V p (V.succ V.empty) →
      ∀ u, V.atPair p V.empty u → Triple A₀ (interpret V Q u))
    (hp : V.mem p (Nₛ).carrier) (pa : V.mem p A₁)
    (tiny : early V p (V.succ V.empty)) :
    p ∈ Rows M z (Nₛ).carrier A₁ t γ ↔
      ∀ u, V.atPair p V.empty u → interpret V Q u ∈ G := by
  let e := checkInclusion M z
  obtain ⟨I',h,dig⟩ := back_vote bk nx.data.collapse z sp.positive
  obtain rfl := start_history it ct nx z ci aq h
  have a₀ := bk.rev.index _ sa
  rw [sp.first] at a₀
  rw [a₀] at dig
  have test (u) (pu : V.atPair p V.empty u) :
      (extension M z).atPair (z.name γ) (e.j V.empty) (e.j u) ↔ interpret V Q u ∈ G := by
    have r := ((short_packet it ct nx hp pa).location _ _ pu).2.2
    have y := ty _ hp tiny _ pu
    have fixed := locked' _ _ hp pu r _ y
    refine (dig _ r).trans (supplied_slot z stock wd pr read y ?_)
    rw [←interpret_lift,fixed]
  constructor
  · exact fun h _ pu => (test _ pu).mp ((pass_iff e).mp h.2.2 _ _ sp.positive pu)
  intro m
  refine ⟨pa,hp,(pass_iff e).mpr ?_⟩
  intro k u _ row
  obtain rfl := ((V.mem_succ _ _).mp (tiny _ ⟨_,row⟩)).resolve_left (V.laws.empty_spec _)
  exact (test _ row).mpr (m _ row)

end IU13B1.Gap
