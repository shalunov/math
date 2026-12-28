import IU13BSkipJoin

import WeftJoint
namespace IU13B1.Skipped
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

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}

variable {g : V.obj}

variable {Γ Δ : Type} {ρ₀ : Γ → Nat → V.obj}
variable {U₀ V₀ W₀ : Γ → V.obj → Prop} {I₀ J₁ K₀ : Γ → V.obj}
variable {d₀' : Nat} {ρ₁ : Δ → Nat → V.obj} {σ₁ : Δ → Γ}

theorem fixed_section (d : Grid V π) (a : Loom.Circuit V A L R f) (m : V.mem i A)
    (K t : V.obj) :
    Rise.Event V (fun x => Loom.pairedTest V A L K π i x t) := by
  obtain ⟨g,u,s⟩ := fixed_column d t
  refine (Loom.pull_event u (Loom.borel_circuit a K m)).agree fun x hx => ?_
  refine ⟨fun h => ⟨_,(u.1.2 x hx).1,s x hx,h⟩,?_⟩
  rintro ⟨r,_,l,h⟩
  rwa [show V.app g x = r from V.laws.ext _ _ fun j => (s x hx j).trans (l j).symm]

theorem compiled_iff (e : Inclusion V W') (d : Grid V π) (a : Loom.Circuit V A L R f)
    (m : V.mem i A) (b : Loom.compiled V A L K π i g)
    (t : W'.mem t₂ (C W')) (z : V.mem x (C V)) :
    Loom.testPoint W' (e.j (V.app g x)) t₂ ↔
    Loom.pairedTest W' (e.j A) (e.j L) (e.j K) (e.j π) (e.j i) (e.j x) t₂ := by
  obtain ⟨l,k,h,w⟩ := b _ z
  rw [w]
  exact Loom.section_test e d h a m t

theorem lift_graph (e : Inclusion V W') (d : Grid V π) (a : Loom.Circuit V A L R f)
    (m : V.mem i A) (b : Loom.compiled V A L K π i g)
    (v : Loom.GraphTrace V Q S X g G e t₂) :
    ∃ U, BorelC W' U ∧ ∀ x y, real V x → real V y → Loom.rootValue V Q S G x y →
      (V.atPair X x y ↔ W'.mem (e.j x) U) := by
  obtain ⟨U,h,p⟩ := fixed_section (Loom.grid_up d e) (a.up e) ((e.mem _ _).mpr m) (e.j K) t₂
  refine ⟨U,h,fun x y hx hy r => ?_⟩
  exact (v.2 _ _ hx hy r).trans ((compiled_iff e d a m b v.1 hx).trans
    (p _ ((FirstTrace.lift_real e x).mpr hx)).symm)

theorem graph_at_one [Countable V.obj] (sys : System V P L T D φ ψ)
    (s : Cross.Stage V P L T D Q R V.empty)
    (ha : V.mem a V.omegaOne) (nz : V.mem V.empty a) (k : Cut V P a J)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (z : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    {t' : (extension N z).obj}
    (d : Grid V π) (c : Loom.Circuit V A T₁ R₁ f)
    (m : V.mem i A) (b : Loom.compiled V A T₁ K π i g)
    (v : Loom.GraphTrace V Q R X g G (checkInclusion N z) t') :
    AtOne sys X := by
  obtain ⟨_,u,h⟩ := lift_graph _ d c m b v
  exact signed_cut sys s ha nz k N z u h

end IU13B1.Skipped
