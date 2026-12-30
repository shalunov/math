import B2CompactStore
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


def lightEnv (V : ZFCModel.{0}) (D U E : V.obj) :=
  (∀ p, V.mem p E → ∃ f, V.Map f V.omega U ∧ lightRow V D V.empty V.omega U p f) ∧
  ∀ f, V.Map f V.omega U → ∃ p, V.mem p E ∧ lightRow V D V.empty V.omega U p f

theorem lightReserve.env (a : lightReserve V D V.empty V.omega A) :
    ∃ E, V.mem E (V.power (V.power (V.power A))) ∧ lightEnv V D (V.power A) E := by
  let U := V.power A
  obtain ⟨E,t⟩ := V.cut (V.power U) (push D (push U (push V.empty (V.env V.omega))))
    (fun s => ∃ f, V.Map f (s 4) (s 2) ∧ lightRow V (s 1) (s 3) (s 4) (s 2) (s 0) f)
    (by unfold lightRow lightCell lightStamp; sets16410)
  change ∀ p, V.mem p E ↔ V.mem p (V.power U) ∧ (∃ f, V.Map f V.omega U ∧
    lightRow V D V.empty V.omega U p f) at t
  refine ⟨E,(V.laws.power_spec _ _).mpr (fun _ m => ((t _).mp m).1),
    fun _ m => ((t _).mp m).2,?_⟩
  intro f g
  obtain ⟨p,y,b⟩ := a.pack f
  exact ⟨p,(t _).mpr ⟨y,f,g,b⟩,b⟩

def lightClosed (V : ZFCModel.{0}) (D e o U E : V.obj) :=
  ∀ p, V.mem p E → ∀ x, V.mem x U → ∃ q, V.mem q E ∧ lightShift V D e o U p q x

theorem lightEnv.closed (h : lightEnv V D U E) : lightClosed V D V.empty V.omega U E := by
  intro p r x y
  obtain ⟨f,m,t⟩ := h.1 _ r
  obtain ⟨b,g,u⟩ := sharp_assignment_push_exists y m
  obtain ⟨q,v,z⟩ := h.2 _ g
  exact ⟨_,v,(t.prepend m g u).mpr z⟩

end IU13B2.Dyadic.InternalTree.Loom
