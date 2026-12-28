import IU13BPairRegulate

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

variable {g₁ h : V.obj}
variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
    (ht : V.mem t V.omegaTwo) (lim : NoLast V t)
    (rd : Rise.Ready V P L A)


theorem one_front (nb : Reading.Master V Q L A b) (ordr : OrderOn V Q L)
    (mp : V.mem p P) (pa : V.mem p A) (fits : Rise.Fits V L i b p) :
    ∃ F, Front V P Q L A i b F ∧ V.atPair F b p := by
  let F := V.singleton (V.ordered b p)
  have edge (x y) : V.atPair F x y ↔ x = b ∧ y = p :=
    ⟨fun h => ordered_inj (M := V) (((V.laws.pair_spec _ _ _).mp h).elim id id),
      by rintro ⟨rfl,rfl⟩; exact (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  have first := (edge b p).mpr ⟨rfl,rfl⟩
  refine ⟨F,⟨?_,fun _ _ _ _ x y _ => ((edge _ _).mp x).2.trans ((edge _ _).mp y).2.symm,
    fun _ h u => ⟨_,_,first,_,h,ordr.refl _ h,u⟩⟩,first⟩
  intro x y h
  obtain ⟨rfl,rfl⟩ := (edge _ _).mp h
  exact ⟨nb.1,ordr.refl _ nb.1,mp,pa,fits⟩

include sys ct ht lim rd in
theorem continue_at [Countable V.obj]
    (ti : V.mem i t) (ia : V.mem i A) (ci : Cut V P i Q)
    (nb : Reading.Master V Q L A b) (prepared : Prepared V P L A i b)
    (mp : V.mem p J) (pa : V.mem p A) (fits : Rise.Fits V L i b p) :
    let ordr := cut_order sys.iter.orderOn ct
    ∃ q, Regulated ordr A q t ∧ Bank13B2.Prefix V q i b ∧ Refines (internalOrder ordr) q p := by
  intro ordr
  obtain ⟨pm,ep⟩ := (ct _).mp mp
  obtain ⟨F,request,base⟩ := one_front nb (cut_order sys.iter.orderOn ci) pm pa fits
  obtain ⟨q,m,pr,track⟩ := regulate sys ct ht lim rd ti ia ci nb prepared request
  have valid := ((Cross.graph ordr).valid _).mp m.1.1
  have qm := ((ct _).mp valid).1
  have e := V.laws.omegaTwo_spec.1.1.1 _ ht _ ti
  have qb := (sys.iter.projections.restrict _ e _ _ qm pr).2.1
  obtain ⟨x,k,r⟩ := track _ _ base _ valid (sys.iter.orderOn.refl _ qm) qb
  obtain rfl := eq_pre k (earlier_prefix sys.iter pm ep)
  exact ⟨q,m,pr,valid,mp,r⟩

end IU13B1.PairedCuts
