import IU13BPriorDecision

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


def Sound (V : ZFCModel.{0}) (P A W B F i : V.obj) :=
  ∀ p, V.mem p P → V.mem p A → early V p i → (Pass V W B p ↔ V.mem p F)

theorem sound_iff (M : Presentation Ω) (g : Generic Ω G) :
    let e := checkInclusion M g
    let E := extension M g
    Sound E (e.j M.carrier) (e.j A) (e.j W) (g.name β) (filterObj M g) (e.j i) ↔
      Agrees M g A W β i := by
  intro e E
  have iff' (q) : E.mem (e.j q) (filterObj M g) ↔ q ∈ G := by
    constructor
    · intro h
      obtain ⟨p,m,l⟩ := (filter_mem M g (e.j q)).mp h
      exact (e.inj p q l) ▸ m
    exact fun m => (filter_mem M g _).mpr ⟨_,m,rfl⟩
  constructor
  · intro t q m l b'
    have k := t _ ((e.mem _ _).mpr m) ((e.mem _ _).mpr l) ((early_iff e).mpr b')
    exact ⟨fun u => (iff' _).mp (k.mp u.2.2),fun u => ⟨l,m,k.mpr ((iff' _).mpr u)⟩⟩
  intro t p m l b'
  obtain ⟨q,r,rfl⟩ := (e.members _ _).mp m
  have y := (e.mem _ _).mp l
  have z := t _ r y ((early_iff e).mp b')
  exact Iff.trans ⟨fun u => z.mp ⟨y,r,u⟩,fun u => (z.mpr u).2.2⟩ (iff' q).symm

theorem disagreement (M : Presentation Ω) (g : Generic Ω G) (d A W β : V.obj) :
    ∃ X, ∀ i, (extension M g).mem i X ↔ (extension M g).mem i ((checkInclusion M g).j d) ∧
      ¬Sound (extension M g) ((checkInclusion M g).j M.carrier) ((checkInclusion M g).j A)
        ((checkInclusion M g).j W) (g.name β) (filterObj M g) i := by
  let N := extension M g
  let e := checkInclusion M g
  exact N.cut (e.j d) (push (e.j M.carrier) (push (e.j A) (push (e.j W)
    (push (g.name β) (N.env (filterObj M g))))))
    (fun s => ¬ Sound N (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
    (by unfold Sound Causal.Pass early support; int16410)

end IU13B1.Prior
