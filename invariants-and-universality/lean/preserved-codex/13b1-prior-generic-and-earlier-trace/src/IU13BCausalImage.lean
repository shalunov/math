import IU13BCausalName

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

def Selects (V : ZFCModel.{0}) (P W f B z : V.obj) :=
  ∃ p, V.mem p P ∧ V.atPair f p z ∧ Pass V W B p

def Selected (N : Presentation Ω) (P W U f β μ : V.obj) :=
  ∀ {G}, ∀ g : Generic Ω G,
    let e := checkInclusion N g
    ∀ z, g.mem z (g.name μ) ↔ g.mem z (e.j U) ∧
      Selects (extension N g) (e.j P) (e.j W) (e.j f) (g.name β) z

theorem select_name (N : Presentation Ω) (P W U f β : V.obj) :
    ∃ μ, Selected N P W U f β μ := by
  have h : Uniform (fun V s => Selects V (s 1) (s 2) (s 3) (s 4) (s 0)) := by
    unfold Selects Pass
    packetFO
  obtain ⟨φ,c⟩ := h
  let val := fun x => (labels_total V N.carrier x).choose
  let s := push (val P) (push (val W) (push (val f) (V.env β)))
  obtain ⟨μ,r⟩ := TraceName.restrict N (val U) φ s
  refine ⟨μ,?_⟩
  intro G g e z
  let E := extension N g
  have old (x) : g.name (val x) = e.j x :=
    (check_eq N g (labels_total V N.carrier x).choose_spec).symm
  refine (r g z).trans ((and_congr Iff.rfl (c E _)).trans ?_)
  change (E.mem z (g.name (val U)) ∧ Selects E (g.name (val P)) (g.name (val W))
    (g.name (val f)) (g.name β) z) ↔ _
  rw [old,old,old,old]
  rfl

theorem pair_at (m : V.Map f A U) (k : V.atPair f p z) : V.mem p A := by
  obtain ⟨_,u,h⟩ := m.1 _ k
  obtain ⟨rfl,_⟩ := ordered_inj h
  exact u

theorem chosen {β : V.obj} (h : Selected M P W U f β μ) (m : V.Map f A U) (n : V.InjOn f A)
    (g : Generic Ω G) (i : V.mem p A) :
    let e := checkInclusion M g
    g.mem (e.j (V.app f p)) (g.name μ) ↔ V.mem p P ∧
      Pass (extension M g) (e.j W) (g.name β) (e.j p) := by
  intro e
  refine (h g _).trans ?_
  constructor
  · rintro ⟨_,x,u,k,r⟩
    obtain ⟨q,y,rfl⟩ := (e.members _ _).mp u
    have pf := (e.graph _ _ _).mp k
    obtain rfl := n _ _ (pair_at m pf) i (map_at m pf)
    exact ⟨y,r⟩
  exact fun z => ⟨(e.mem _ _).mpr (m.2 _ i).1,_,(e.mem _ _).mpr z.1,
    (e.graph _ _ _).mpr (m.2 _ i).2,z.2⟩

end IU13B1.Causal
