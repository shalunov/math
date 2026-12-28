import IU13BPriorStride

namespace IU13B1.Prior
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


variable (s₃ : Cross.Stage V P L T D Q R V.empty)
    (mt₃ : Mounted s₃ X Y U H) (A₃ : Stock V)

include mt₃ in
theorem prior_name [Countable V.obj] (N : Presentation Ω) (W ρ : V.obj) :
    ∃ μ, ∀ {G F}, ∀ g : Generic Ω G, Generic (tripleOrder A₃) F → Starts V Q R G F →
      Visible (checkInclusion N g) (g.name μ) (Pull V W ρ F) := by
  obtain ⟨B,tr,i⟩ := ground_transitive_cover V R
  obtain ⟨_,b,m⟩ := Fragment.Read.evaluate tr Q
  have at_root {r u} (l : V.mem r R) (e : V.atPair r V.empty u) :
      V.atPair b u (interpret V Q u) := by
    have j := (Fragment.components tr (tr _ (tr _ i _ l) _ e)).2
    rw [interpret,←(interprets _ _ _).choose_spec _ _ _ m j]
    exact (m.map.2 _ j).2
  obtain ⟨D,d⟩ := V.relate W R (push V.empty (push b (V.env ρ)))
    (fun s => ∃ u y, V.atPair (s 1) (s 2) u ∧ V.atPair (s 3) u y ∧ V.atPair (s 4) (s 0) y)
      (by int16410)
  obtain ⟨μ,t⟩ := Sparse.represents N W D
  refine ⟨μ,?_⟩
  intro G F g y k
  have eq : Pull V W D G = Pull V W ρ F := by
    ext x
    constructor
    · rintro ⟨a,r,h,n⟩
      obtain ⟨_,_,_,l,w⟩ := d.1 _ n
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
      obtain ⟨u,v,c,j,e⟩ := (d.2 _ _ a l).mp n
      have z := (map_at m.map (at_root l c)).symm.trans (map_at m.map j)
      exact ⟨a,v,z ▸ (k _ l).mp h u c,e⟩
    rintro ⟨a,v,h,n⟩
    obtain ⟨r,u,l,c,e⟩ := every_slot s₃ mt₃ _ (y.valid _ h)
    exact ⟨a,r,(Sparse.read_slot s₃ k l c).mpr (e.symm ▸ h),
      (d.2 _ _ a l).mpr ⟨u,v,c,e ▸ at_root l c,n⟩⟩
  exact eq ▸ t g

variable (h₃ : Generic (internalOrder s₃.it.orderOn) G) (F₃ : Stock (s₃.world h₃))
    (N₃ : Presentation (tripleOrder F₃))
    {G' : Set V.obj} (g' : Generic (internalOrder s₃.it.orderOn) G')
    (y : Generic (tripleOrder F₃) (projected (checkInclusion s₃.site (s₃.before h₃)) Z))

theorem from_root (pu : Pulse s₃ h₃ F₃ N₃ y g') :
    Starts V Q R (segment V G' R) Z := by
  intro p m
  obtain ⟨_,q,e,k⟩ := root_viable s₃ h₃ m
  have iff' (u) : (s₃.before h₃).name u ∈ projected (checkInclusion s₃.site (s₃.before h₃)) Z ↔
      interpret V Q u ∈ Z := by
    rw [←(root_name s₃ h₃).1 u]
    exact projected_iff _ _
  constructor
  · intro a u l
    obtain ⟨_,_,_,b⟩ := (pu.2.1 _ m).mp a.1
    exact (iff' _).mp (b _ l)
  exact fun t => ⟨(pu.2.1 _ m).mpr ⟨q,e,k,fun u b => (iff' _).mpr (t _ b)⟩,m⟩

end IU13B1.Prior
