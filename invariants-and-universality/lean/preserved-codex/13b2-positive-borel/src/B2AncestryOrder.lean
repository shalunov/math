import B2AncestryCompose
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}

variable (s₄ : linkSeries V L D E U U₁) (t₁ : pathTable V L D E J)

include s₄ t₁ in
theorem linkSeries.order :
    ∃ I, ∀ i k, V.atPair I i k ↔ i ≠ k ∧ ∃ f, StageArrow V J i k f := by
  obtain ⟨I,q⟩ := V.relate V.omega V.omega (V.env J)
    (fun s => s 0 ≠ s 1 ∧ ∃ f, StageArrow V (s 2) (s 0) (s 1) f) (by unfold StageArrow; sets16410)
  change V.Rel V.omega V.omega I (fun i k => i ≠ k ∧ ∃ f, StageArrow V J i k f) at q
  refine ⟨I,fun i k => ?_⟩
  constructor
  · intro b
    obtain ⟨_,_,m,n,p⟩ := q.1 _ b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) p
    exact (q.2 _ _ m n).mp b
  rintro ⟨a,f,b⟩
  have h := s₄.valid t₁ b
  exact (q.2 _ _ h.1 h.2.1).mpr ⟨a,_,b⟩

include s₄ t₁ in
theorem linkSeries.root (w : V.mem n V.omega) :
    ∃ j, StageArrow V J V.empty n j := by
  obtain ⟨Z,u⟩ := V.cut V.omega (push J (V.env V.empty))
    (fun s => ¬∃ j, StageArrow V (s 1) (s 2) (s 0) j) (by unfold StageArrow; sets16410)
  change ∀ n, V.mem n Z ↔ V.mem n V.omega ∧ ¬∃ j, StageArrow V J V.empty n j at u
  by_contra bad
  obtain ⟨i,t,v⟩ := V.laws.foundation _ (nonempty_set ((u _).mpr ⟨w,bad⟩))
  obtain ⟨a,d⟩ := (u _).mp t
  apply d
  rcases omega_split a with rfl|⟨k,z,rfl⟩
  · obtain ⟨j,p,_⟩ := s₄.same t₁ a
    exact ⟨j,p⟩
  have h : ∃ j, StageArrow V J V.empty (V.app D k) j := Classical.byContradiction fun b =>
    v _ (s₄.earlier _ z) ((u _).mpr ⟨(s₄.parents.2 _ z).1,b⟩)
  obtain ⟨j,p⟩ := h
  obtain ⟨f,q,_⟩ := s₄.advance t₁ z p
  exact ⟨f,q⟩

include s₄ t₁ in
theorem linkSeries.mounted (w : V.mem n V.omega) :
    StageArrow V J (V.app D n) (V.succ n) (V.app E n) := by
  have t := (s₄.parents.2 _ w).1
  obtain ⟨i,p,e⟩ := s₄.same t₁ t
  obtain ⟨j,q,h⟩ := s₄.advance t₁ w p
  have z := graph_ext (s₄.valid t₁ q).2.2.1 (s₄.arrows _ w).1 (fun x a => by rw [h _ a,e _ a])
  rwa [← z]

end IU13B2.Dyadic.InternalTree.Loom
