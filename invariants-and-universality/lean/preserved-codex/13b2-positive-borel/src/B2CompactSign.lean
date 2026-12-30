import B2CompactShift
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


variable {p' f₁ : V.obj}

def lightTrue (V : ZFCModel.{0}) (D e o U S c p : V.obj) :=
  ∃ q, V.mem q S ∧ lightShift V D e o U p q c

theorem lightTrue.ticket (V : ZFCModel.{0}) (D e o U S c p : Nat) :
    relativeTicket V (fun _ s => lightTrue V (s D) (s e) (s o) (s U) (s S) (s c) (s p)) := by
  unfold lightTrue
  apply relativeTicket.hit
  apply lightShift.ticket

theorem lightTrue.code (V : ZFCModel.{0}) (D e o U S c p : Nat) :
    V.D (fun s => lightTrue V (s D) (s e) (s o) (s U) (s S) (s c) (s p)) := by
  unfold lightTrue lightShift lightCell lightStamp
  sets16410

theorem lightShift.inputs (r : lightRow V D V.empty V.omega U p f)
    (s : lightRow V D V.empty V.omega U p' f₁)
    (m : V.Map f V.omega U) (n : V.Map f₁ V.omega U)
    (a : lightShift V D V.empty V.omega U p q x)
    (b : lightShift V D V.empty V.omega U p' q y)
    (xu : V.mem x U) : x = y ∧ f = f₁ := by
  refine ⟨(b.1 _ xu).mp ((a.1 _ xu).mpr rfl),V.map_ext m n ?_⟩
  intro i w
  obtain ⟨h,k⟩ := m.2 _ w
  have u := V.laws.infinity.1.2 _ w
  exact (map_at n ((s _ w _ h).mp ((b.2 _ w _ u rfl _ h).mp
    ((a.2 _ w _ u rfl _ h).mpr ((r _ w _ h).mpr k))))).symm

theorem lightShift.recode (r : lightRow V D V.empty V.omega U p f)
    (s : lightRow V D V.empty V.omega U p' f)
    (a : lightShift V D V.empty V.omega U p q x) :
    lightShift V D V.empty V.omega U p' q x :=
  ⟨a.1,fun _ w _ z e _ h => (a.2 _ w _ z e _ h).trans ((r _ w _ h).trans (s _ w _ h).symm)⟩

end IU13B2.Dyadic.InternalTree.Loom
