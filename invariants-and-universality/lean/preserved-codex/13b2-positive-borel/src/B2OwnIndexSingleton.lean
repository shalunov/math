import B2OwnIndexSound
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


theorem markTupleOne (d : V.mem j J) (r : ¬V.mem j i) :
    ∃ f, markedTuple V J i (V.succ V.empty) f ∧ V.app f V.empty = j := by
  obtain ⟨R,a⟩ := V.relate (V.succ V.empty) J (V.env j) (fun t => t 1 = t 2) (by sets16410)
  change V.Rel (V.succ V.empty) J R (fun _ x => x = j) at a
  obtain ⟨f,m,w⟩ := select a (fun _ _ => ⟨_,d,rfl⟩)
  refine ⟨f,⟨m,fun _ h => by rw [w _ h]; exact r,?_⟩,w _ (at_top _ _)⟩
  intro x y _ hy xy
  have v := ((V.mem_succ _ _).mp hy).resolve_left (V.laws.empty_spec _)
  exact (V.laws.empty_spec _ (v ▸ xy)).elim

theorem markTupleRead (m : V.mem j X) (n : V.mem β X) :
    ∃ f, V.Map f V.omega X ∧ sharpEMLookup V f = push j (fun _ => β) ∧
      ∀ i, V.mem i V.omega → (i = V.empty ∧ V.app f i = j) ∨ (i ≠ V.empty ∧ V.app f i = β) := by
  obtain ⟨q,r,b⟩ := sharp_em_constant_assignment n
  obtain ⟨f,h,a⟩ := sharp_assignment_push_exists m r
  have s (x) (z : V.mem x V.omega) : V.app f (V.succ x) = β :=
    (map_at h (a.2 _ _ _ z rfl (r.2 _ z).2)).trans (b x z)
  refine ⟨f,h,?_,?_⟩
  · funext i
    cases i with
    | zero => exact map_at h a.1
    | succ i => exact s _ (sharp_tag_natural V i)
  intro i t
  rcases omega_split t with rfl|⟨x,w,rfl⟩
  · exact .inl ⟨rfl,map_at h a.1⟩
  exact .inr ⟨V.succ_ne _,s _ w⟩

end IU13B2.Dyadic.InternalTree.Loom
