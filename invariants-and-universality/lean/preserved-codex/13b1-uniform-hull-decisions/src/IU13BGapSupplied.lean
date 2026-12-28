import IU13BGapBackSuccessor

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


variable (z : Generic Ω Z)
variable {A₀ : Stock V}

def Supplies (M : Presentation Ω) (A₀ : Stock V) (I a : V.obj) :=
  ∀ x, Triple A₀ x → ∃ q u, V.mem q M.carrier ∧ early V q (V.succ a) ∧
      V.atPair q a u ∧ interpret V I u = x ∧ ∀ v, V.atPair q a v → v = u

theorem initial_filter (pr : ∀ q, V.mem q I ↔ q ∈ Z ∧ early V q a) :
    Initial (extension M z) (filterObj M z) ((checkInclusion M z).j a) ((checkInclusion M z).j I) := by
  let e := checkInclusion M z
  intro v
  rw [e.members,show (extension M z).mem v (filterObj M z) ↔ _ from filter_mem M z v]
  constructor
  · rintro ⟨q,m,rfl⟩
    exact ⟨⟨q,((pr _).mp m).1,rfl⟩,(early_iff e).mpr ((pr _).mp m).2⟩
  rintro ⟨⟨q,h,rfl⟩,m⟩
  exact ⟨q,(pr q).mpr ⟨h,(early_iff e).mp m⟩,rfl⟩

theorem supplied_slot (sp : Supplies M A₀ I a) (wd : Verdict M z a)
    (pr : ∀ q, V.mem q I ↔ q ∈ Z ∧ early V q a)
    (read : ∀ x, V.mem x M.carrier → early V x (V.succ a) →
      (x ∈ Z ↔ ∀ u, V.atPair x a u → interpret V I u ∈ G))
    {Y' v' : (extension M z).obj} (hx : Triple A₀ x)
    (eq : (checkInclusion M z).j x = interpret (extension M z) Y' v') :
    Causal.Slot (extension M z) (filterObj M z) (extension M z).omega
      ((checkInclusion M z).j a) Y' v' ↔ x ∈ G := by
  let e := checkInclusion M z
  obtain ⟨q,u,m,h,b,rfl,only⟩ := sp _ hx
  have ini := initial_filter (M := M) z pr
  have same : Causal.Slot (extension M z) (filterObj M z) (extension M z).omega
      (e.j a) Y' v' ↔ Causal.Slot (extension M z) (filterObj M z) (extension M z).omega
      (e.j a) (e.j I) (e.j u) := by
    rw [slot_value ini,slot_value ini,←eq,interpret_lift]
  rw [same]
  obtain ⟨yes,no⟩ := wd _ m
  constructor
  · intro slot
    have ok : q ∈ Z := by
      by_contra ne
      obtain ⟨i,v,w,k,t⟩ := no ne
      obtain rfl := ((V.mem_succ _ _).mp (h _ ⟨_,w⟩)).resolve_left k
      obtain rfl := only _ w
      exact (t _ ini).2.mp slot
    exact (read _ m h).mp ok _ b
  intro l
  have ok := (read _ m h).mpr (fun v w => (only v w).symm ▸ l)
  exact (yes ok _ _ b _ ini).2.mpr trivial

end IU13B1.Gap
