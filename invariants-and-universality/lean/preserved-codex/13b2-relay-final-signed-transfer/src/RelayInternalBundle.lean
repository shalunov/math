import RelayInternalMark
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

structure SmallBundle (V : ZFCModel.{0}) (U : V.obj) (θ : SilverLanguage.Formula (Fin 2))
    (P L τ γ α β₀ B s : V.obj) : Prop where
  index : V.mem α U
  bound : V.mem β₀ U
  code : V.mem B U
  diagram : V.mem s U
  width : V.Ordinal α
  length : V.Ordinal β₀
  subset : V.sub B β₀
  sign : sectionAt V U θ ⟨B,code⟩ ⟨s,diagram⟩
  data : ∃ X R g T N, V.mem X U ∧ V.mem R U ∧ V.mem g U ∧ V.mem T U ∧ V.mem N U ∧
    Marked V α X R β₀ g B T N (bundle V P L τ γ)

theorem SmallBundle.unique {θ : SilverLanguage.Formula (Fin 2)} (h : SmallBundle V U θ P L τ γ α β₀ B s)
    (k : readsBundle V α B Q R N δ) :
    P = Q ∧ L = R ∧ τ = N ∧ γ = δ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,v⟩ := h.data
  exact bundle_unique ⟨_,_,_,_,_,_,v⟩ k

theorem small_bundle (c : InnerHull V l H A U f) (d : bothWays V A)
    (θ : SilverLanguage.Formula (Fin 2)) (m : silverReversed θ ∈ l)
    (a : V.mem α A) (b : V.mem X A) (r : V.mem R A) (j : V.mem β₀ A) (z : V.mem g A)
    (u : V.mem B A) (v : V.mem T A) (n : V.mem N A) (i : V.mem s A)
    (p : V.mem P A) (e : V.mem L A) (x : V.mem τ A) (y : V.mem γ A)
    (w : Marked V α X R β₀ g B T N (bundle V P L τ γ)) (t : silverAt V θ B s) :
    SmallBundle V U θ (V.app f P) (V.app f L) (V.app f τ) (V.app f γ)
      (V.app f α) (V.app f β₀) (V.app f B) (V.app f s) := by
  obtain ⟨k,o⟩ := pack_bundle c.c p e x y
  have h := pack_mark c.c d a b r j z u v n k w
  rw [o] at h
  have q (x) (m : V.mem x A) := (c.c.maps.1.2 x m).1
  refine ⟨q _ a,q _ j,q _ u,q _ i,h.addresses.square.1,h.addresses.ord,h.bounded,?_,
    _,_,_,_,_,q _ b,q _ r,q _ z,q _ v,q _ n,h⟩
  let ρ := Arg V s B B
  apply (sectionAt_iff θ _ _ (fun l => V.app f (ρ l)) rfl rfl).mp
  apply (c.sat m (r₀ := ρ) (by rintro (_|(_|_)) <;> first | exact i | exact u)).mpr
  apply (silver_realize θ ![1,0] ![B,s] ρ ?_).mpr t
  intro k
  cases k using Fin.cases with
  | zero => rfl
  | succ k => rw [Fin.eq_zero k]; rfl

end IU13B2.Dyadic.InternalTree.Loom
