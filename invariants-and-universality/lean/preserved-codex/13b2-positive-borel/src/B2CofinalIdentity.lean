import B2CofinalTests
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.testValue (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (span : NominalSpan V A B f I)
    (e : V.atPair L g₀ a) (v : V.atPair (V.app f g₀) a x) :
    fiberValue V p g₀ a = x := by
  obtain ⟨R,r⟩ := V.cut T (push L (push p (V.env f))) (fun s =>
    ∃ g a h x w, w = V.ordered g a ∧ V.atPair (s 1) g a ∧ V.atPair (s 2) w (s 0) ∧
      V.atPair (s 3) g h ∧ V.atPair h a x ∧ s 0 ≠ x) (by int16410)
  change ∀ y, V.mem y R ↔ V.mem y T ∧ ∃ g a h x w, w = V.ordered g a ∧ V.atPair L g a ∧ V.atPair p w y ∧
      V.atPair f g h ∧ V.atPair h a x ∧ y ≠ x at r
  have enters : ∀ g i y, V.atPair L g i → V.atPair (V.app f g) i y →
      fiberValue V p g i ≠ y → V.mem (fiberValue V p g i) R := by
    intro g i y m n u
    have k := c₀.map.2 _ (inc _ m)
    exact (r _).mpr ⟨k.1,_,_,_,_,_,rfl,m,k.2,(c₀.base.arrow.1.2 _ (c₀.testInput l sub m).1).2,n,u⟩
  by_contra ne
  have ex := enters _ _ _ e v ne
  obtain ⟨b,o,w⟩ := V.laws.foundation R (by rintro rfl; exact V.laws.empty_spec _ ex)
  obtain ⟨_,g,i,h,y,_,rfl,m,n,hf,t,u⟩ := (r _).mp o
  rw [← map_at c₀.base.arrow.1 hf] at t
  have eq : fiberValue V p g i = b := map_at c₀.map n
  rw [← eq] at w u
  have same : ∀ g' i' y', V.atPair L g' i' → V.atPair (V.app f g') i' y' →
      V.mem (fiberValue V p g' i') (fiberValue V p g i) → fiberValue V p g' i' = y' := by
    intro g' i' y' e' v' z
    by_contra ne'
    exact w _ z (enters _ _ _ e' v' ne')
  apply u
  apply V.laws.ext
  intro z
  constructor
  · intro mz
    obtain ⟨a',aL,rfl⟩ := c₀.back l inc sub m mz
    obtain ⟨g',i',_,_,rfl,_,_,_,_,_,_⟩ := l.classes.entry aL
    obtain ⟨s',D,k,d⟩ := c₀.testInput l sub (show V.atPair L g' i' from aL)
    obtain ⟨y',v'⟩ := c₀.literal k d s'
    have yz := (c₀.testMem l sub aL v' m t).mp mz
    change V.mem (fiberValue V p g' i') y
    rw [same g' i' y' aL v' mz]
    exact yz
  intro mz
  have tr := c₀.base.target
  have oo := tr _ (c₀.base.arrow.1.2 _ (c₀.testInput l sub m).1).1 _ t
  have u₀ := tr _ oo (V.pair i y) ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have yB := tr _ (tr _ u₀ _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _ mz
  obtain ⟨g',i',e',v'⟩ := c₀.names l sub span yB
  have yz := (c₀.testMem l sub e' v' m t).mpr mz
  rw [← same g' i' z e' v' yz]
  exact yz


end IU13B2.Dyadic.InternalTree.Loom
