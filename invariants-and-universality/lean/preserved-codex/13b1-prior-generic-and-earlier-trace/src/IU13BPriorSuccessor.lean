import IU13BPriorPosition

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


theorem shorten (b : V.sub i d) (z₀ : Bank13B2.Prefix V p d y)
    (r₀ : Bank13B2.Prefix V p i x) : Bank13B2.Prefix V y i x := by
  intro t
  constructor
  · intro m
    obtain ⟨m',a,v,e,h⟩ := (r₀ _).mp m
    exact ⟨(z₀ _).mpr ⟨m',_,_,e,b _ h⟩,_,_,e,h⟩
  exact fun h => (r₀ _).mpr ⟨((z₀ _).mp h.1).1,h.2⟩

theorem successor (s' : Cross.Stage V P L T D Q R i)
    (gen : Generic (internalOrder s'.it.orderOn) G)
    (mt' : Mounted s' X Y U H) (ct : Cut V P d J) (hd : V.mem d V.omegaTwo)
    (hi : V.mem i d) (hp : V.mem p P) (entry : V.atPair p i u)
    (r₀ : Bank13B2.Prefix V p i x) (r₁ : Bank13B2.Prefix V p (V.succ i) y)
    (ok : x ∈ G) :
    let N := Cross.graph (cut_order s'.it.orderOn ct)
    let h := segment_generic s'.it hd ct gen
    let E := extension N h
    let e := checkInclusion N h
    ∀ F, Initial E (filterObj N h) (e.j i) F →
      (∀ B : Stock E, Triple B (interpret E F (e.j u))) ∧
      (y ∈ G ↔ Causal.Slot E (filterObj N h) E.omega (e.j i) F (e.j u)) := by
  intro N h E e F ini
  obtain ⟨B⟩ := stock_exists (s'.world gen)
  obtain ⟨ι,k⟩ := position s' gen mt' B ct hd hi
  obtain ⟨eq,test⟩ := k F ini
  obtain ⟨_,_,_,tab,next,_⟩ := mt'.evaluated gen B
  have hy := (s'.right _).mpr ⟨(s'.it.projections.restrict _ (next_coord s'.here) _ _ hp r₁).1,
    prefix_early r₁⟩
  have hx : x ∈ segment V G Q := ⟨ok,(s'.left _).mpr ⟨gen.valid _ ok,prefix_early r₀⟩⟩
  have lt : V.atPair y i u := (r₁ _).mpr ⟨entry,_,_,rfl,(V.mem_succ _ _).mpr (.inr rfl)⟩
  have pr := shorten (fun _ m => (V.mem_succ _ _).mpr (.inl m)) r₁ r₀
  obtain ⟨z,_,kz,rfl,per⟩ := ((s'.it.conditions _).mp hp).2 _ _ entry
  have good := tab.names u ⟨z,(eq_pre r₀ kz) ▸ hx,per⟩
  refine ⟨fun B' => (eq u) ▸ triple_up ι B' good,?_⟩
  refine Iff.trans ?_ (test u good).symm
  refine ⟨fun h' => ((next y x hy pr).mp ⟨h',hy⟩).2 _ lt,?_⟩
  intro a'
  refine ((next y x hy pr).mpr ⟨hx,?_⟩).1
  intro v m
  obtain rfl := ((s'.it.conditions _).mp hp).1.2.1 _ _ _ entry ((r₁ _).mp m).1
  exact a'

end IU13B1.Prior
