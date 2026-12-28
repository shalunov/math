import IU13BPriorSuccessor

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


theorem image_prefix (e : Inclusion V W') (pr : Bank13B2.Prefix V p i x) :
    Bank13B2.Prefix W' (e.j p) (e.j i) (e.j x) := by
  intro t
  constructor
  · intro h
    obtain ⟨z,m,rfl⟩ := (e.members _ _).mp h
    obtain ⟨a,b,c,rfl,hb⟩ := (pr _).mp m
    exact ⟨(e.mem _ _).mpr a,_,_,e.ordered b c,(e.mem _ _).mpr hb⟩
  rintro ⟨m,b,c,rfl,hb⟩
  obtain ⟨r,v,rp,rfl,rfl⟩ := Large.Emb.Eval.old_edge e (show W'.atPair (e.j p) b c from m)
  rw [←e.ordered]
  exact (e.mem _ _).mpr ((pr _).mpr ⟨rp,_,_,rfl,(e.mem _ _).mp hb⟩)

def Miss (V : ZFCModel.{0}) (F p i : V.obj) :=
  (∃ v, V.atPair p i v) ∧ ¬ ∃ x, V.mem x F ∧ Bank13B2.Prefix V p (V.succ i) x

theorem miss_iff (g : Generic Ω G) (pr : Bank13B2.Prefix V p (V.succ i) x) :
    let e := checkInclusion M g
    Miss (extension M g) (filterObj M g) (e.j p) (e.j i) ↔
      (∃ v, V.atPair p i v) ∧ x ∉ G := by
  intro e
  have a := image_prefix e pr
  rw [e.succ] at a
  constructor
  · rintro ⟨⟨v,h⟩,n⟩
    obtain ⟨b,c,k,h',_⟩ := Large.Emb.Eval.old_edge e h
    obtain rfl := e.inj _ _ h'
    exact ⟨⟨_,k⟩,fun m => n ⟨_,(filter_mem M g _).mpr ⟨_,m,rfl⟩,a⟩⟩
  rintro ⟨⟨v,h⟩,n⟩
  refine ⟨⟨_,(e.graph _ _ _).mpr h⟩,?_⟩
  rintro ⟨z,hz,zp⟩
  obtain rfl := eq_pre zp a
  obtain ⟨q,qg,y⟩ := (filter_mem M g (e.j x)).mp hz
  exact n ((e.inj q x y) ▸ qg)

end IU13B1.Prior
