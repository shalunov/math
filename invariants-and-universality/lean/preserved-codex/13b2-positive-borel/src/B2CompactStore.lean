import B2CompactSign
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


variable {C : V.obj}
theorem lightReserve.store (a : lightReserve V D V.empty V.omega A)
    (l : V.sub C (V.power A)) (T : V.obj) :
    ∃ S, V.mem S (V.power (V.power (V.power A))) ∧
    ∀ c, V.mem c C → ∀ f, V.Map f V.omega (V.power A) →
    ∀ p, lightRow V D V.empty V.omega (V.power A) p f →
    (lightTrue V D V.empty V.omega (V.power A) S c p ↔ V.atPair T c f) := by
  let U := V.power A
  obtain ⟨S,t⟩ := V.cut (V.power U) (push C (push T (push D (push U
    (push V.empty (V.env V.omega))))))
    (fun s => ∃ c f p, V.mem c (s 1) ∧ V.atPair (s 2) c f ∧ V.Map f (s 6) (s 4) ∧
      lightRow V (s 3) (s 5) (s 6) (s 4) p f ∧ lightShift V (s 3) (s 5) (s 6) (s 4) p (s 0) c)
    (by unfold lightRow lightShift lightCell lightStamp; sets16410)
  change ∀ q, V.mem q S ↔ V.mem q (V.power U) ∧ (∃ c f p,
    V.mem c C ∧ V.atPair T c f ∧ V.Map f V.omega U ∧ lightRow V D V.empty V.omega U p f ∧
    lightShift V D V.empty V.omega U p q c) at t
  refine ⟨S,(V.laws.power_spec _ _).mpr (fun _ q => ((t _).mp q).1),?_⟩
  intro c cc f m p r
  constructor
  · rintro ⟨q,y,h⟩
    obtain ⟨_,c',f',p',_,z,b,s,g⟩ := (t _).mp y
    obtain ⟨rfl,rfl⟩ := h.inputs r s m b g (l _ cc)
    exact z
  intro y
  obtain ⟨f',mf,b⟩ := sharp_assignment_push_exists (l _ cc) m
  obtain ⟨q,z,s⟩ := a.pack f'
  have j := (r.prepend m mf b).mpr s
  exact ⟨_,(t _).mpr ⟨z,c,f,p,cc,y,m,r,j⟩,j⟩

end IU13B2.Dyadic.InternalTree.Loom
