import IU13BPairEntries

namespace IU13B1.PairedCuts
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

open IU13B1.Gap


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (trn : Translation (Cross.graph ordr) (Cross.graph other) d A U f b π v W j K β μ R S D T σ)

    (sh : ∀ x, V.mem x (Cross.graph ordr).carrier → V.mem x A → Hulls.Packet V A d x)
    (next : ClosedNext V A) (lim : NoLast V d) (top : V.mem d V.omegaTwo)
    (proj : Projections V P L)

def ReadsAll (ordr : OrderOn V P L) (A W η : V.obj) :=
  ∀ {Z}, ∀ z : Generic (internalOrder ordr) Z,
    Rows (Cross.graph ordr) z (Cross.graph ordr).carrier A W η = Reading.Trace V A Z

include src sh proj top in
theorem reads (old : ∀ {Z}, Generic (internalOrder ordr) Z →
    ∀ x, V.mem x P → early V x a → x ∈ Z)
    (slot : ∀ {Z}, Generic (internalOrder ordr) Z →
      ∀ x, V.mem x P → (x ∈ Z ↔ ∀ y, V.mem y x → Occurs V Z y)) :
    ∃ η, Entries (Cross.graph ordr) η ∧ ReadsAll ordr A W η := by
  let N := Cross.graph ordr
  obtain ⟨η,read⟩ := PairedCuts.entries N
  refine ⟨η,read,?_⟩
  intro Z z
  have am := V.laws.omegaTwo_spec.1.1.1 _ top _ src.position
  ext x
  constructor
  · rintro ⟨xa,xp,e⟩
    have m := (N.valid _).mp xp
    refine ⟨xa,(slot z _ m).mpr ?_⟩
    intro y hy
    have v₀ := sh _ xp xa
    obtain ⟨k,u,rfl⟩ := v₀.shape _ hy
    obtain ⟨id,ia,_⟩ := v₀.location k u hy
    by_cases l : V.mem k a
    · obtain ⟨r,pr⟩ := prefix_exists V x a
      have h := (proj.restrict _ am _ _ m pr).1
      exact ⟨r,old z _ h (prefix_early pr),(restrict_pair pr _ _).mpr ⟨hy,l⟩⟩
    have kw := (src.spine.coords _).mpr ⟨ia,id,l⟩
    exact (read z k u).mp ((pass_iff (checkInclusion N z)).mp e k u kw hy)
  rintro ⟨xa,y⟩
  refine ⟨xa,(N.valid _).mpr (z.valid _ y),(pass_iff (checkInclusion N z)).mpr ?_⟩
  exact fun _ _ _ e => (read z _ _).mpr ⟨x,y,e⟩

end IU13B1.PairedCuts
