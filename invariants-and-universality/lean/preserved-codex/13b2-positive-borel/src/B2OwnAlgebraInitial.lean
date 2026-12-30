import B2OwnAlgebraZero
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


theorem wordStretch.one (r : wordStretch V κ J W U N Z F A T π) (u : V.mem x U) :
    ∃ Y H a, blockPlacement V Y J H ∧ wordSample V U Z F Y H x a := by
  obtain ⟨_,b⟩ := r.block
  obtain ⟨Y,H,a,_,_,s,h,_⟩ := r.towordSystem.triple r.ord b u u u
  exact ⟨Y,H,a,s,h⟩

theorem wordStretch.fixed (r : wordStretch V κ J W U N Z F A T π)
    (g : containsConstants V κ W X A) (v : V.isTrans X) (u : V.mem a X)
    (l : baseWord V U V.empty N Z F x a) : V.app π x = a := by
  obtain ⟨D,h⟩ := V.cut X (push U (push V.empty (push N (push Z (push F (V.env π))))))
    (fun s => ∃ x, baseWord V (s 1) (s 2) (s 3) (s 4) (s 5) x (s 0) ∧ ¬V.atPair (s 6) x (s 0))
    (by unfold baseWord; sets16410)
  change ∀ a, V.mem a D ↔ V.mem a X ∧ ∃ x, baseWord V U V.empty N Z F x a ∧ ¬V.atPair π x a at h
  by_contra bad
  have w := (h _).mpr ⟨u,x,l,fun e => bad (map_at r.map e)⟩
  obtain ⟨b,d,m⟩ := V.laws.foundation D (fun e => V.laws.empty_spec _ (e ▸ w))
  obtain ⟨y,c,t,k⟩ := (h _).mp d
  have f (i) (z : V.mem i b) : ∃ j, baseWord V U V.empty N Z F j i ∧ V.app π j = i := by
    have q := v _ y _ z
    obtain ⟨j,j'⟩ := r.base g q
    refine ⟨j,j',map_at r.map ?_⟩
    by_contra p
    exact m i z ((h _).mpr ⟨q,j,j',p⟩)
  apply k
  have e : V.app π c = b := by
    apply V.laws.ext
    intro i
    constructor
    · intro z
      obtain ⟨p,d,rfl⟩ := r.onto _ (r.tr _ (r.map.2 _ t.1).1 _ z)
      obtain ⟨Y,H,a,s,w⟩ := r.one d
      have q := (r.edge _ _ _ _ _ _ s w (r.base_sample t Y H)).mp z
      obtain ⟨j,j',p'⟩ := f _ q
      have eq := (r.equal _ _ _ _ _ _ s w (r.base_sample j' Y H)).mpr rfl
      rwa [eq,p']
    intro z
    obtain ⟨j,j',p'⟩ := f _ z
    obtain ⟨Y,H,_,s,_⟩ := r.one j'.1
    rw [← p']
    exact (r.edge _ _ _ _ _ _ s (r.base_sample j' Y H) (r.base_sample t Y H)).mpr z
  exact e ▸ (r.map.2 _ t.1).2

end IU13B2.Dyadic.InternalTree.Loom
