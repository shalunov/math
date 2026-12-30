import B2RankCertificate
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

theorem heightCover.lower (c : heightCover V γ T x y A θ G)
    (o : V.Ordinal θ) (k : V.sub (entryBank V T) A)
    (h : heightDiagram V γ T x y B δ f) (p : V.mem w A) (b : V.mem w B)
    (a : V.mem α θ) (t : V.atPair G w α) : ¬V.mem α (V.app f w) := by
  intro e
  obtain ⟨D,r⟩ := V.cut θ (push A (push B (push f (V.env G))))
    (fun s => ∃ u v, V.mem u (s 1) ∧ V.mem u (s 2) ∧ V.atPair (s 3) u v ∧
      V.atPair (s 4) u (s 0) ∧ V.mem (s 0) v) (by sets16410)
  change ∀ z, V.mem z D ↔ V.mem z θ ∧ ∃ u v, V.mem u A ∧ V.mem u B ∧
    V.atPair f u v ∧ V.atPair G u z ∧ V.mem z v at r
  have d := (r _).mpr ⟨a,w,_,p,b,(h.graph.2 _ b).2,t,e⟩
  obtain ⟨z,q,minimal⟩ := V.laws.foundation _ (nonempty_set d)
  obtain ⟨z₀,u,_,ua,ub,m,g₀,z₁⟩ := (r z).mp q
  rw [←map_at h.graph m] at z₁
  obtain ⟨v,l,ne⟩ := h.cofinal ub z₁
  have va := k _ l.entries.2
  have vb := (h.bound _ _ l).2
  obtain ⟨j,jz,g₁⟩ := c _ ua _ z₀ g₀ _ va l
  have lo := (ord_compare (ord_mem h.ord (h.graph.2 _ vb).1) (ord_mem o z₀)).resolve_right ne
  exact minimal _ jz ((r _).mpr ⟨o.1 _ z₀ _ jz,v,_,va,vb,(h.graph.2 _ vb).2,g₁,lo _ jz⟩)

theorem heightCover.widen (c : heightCover V γ T x y A θ G)
    (p : ∀ v, V.mem v A → linkedAt V V.omega γ T x y w v →
      ∃ b, V.mem b α ∧ V.atPair G v b) :
    heightCover V γ T x y A θ (V.sUnion (V.pair G (V.singleton (V.ordered w α)))) := by
  have add z (q : V.mem z G) : V.mem z (V.sUnion (V.pair G (V.singleton (V.ordered w α)))) :=
    (V.laws.union_spec _ _).mpr ⟨G,(V.laws.pair_spec _ _ _).mpr (.inl rfl),q⟩
  intro u ua z zθ t v va l
  obtain ⟨H,h,r⟩ := (V.laws.union_spec _ _).mp t
  rcases (V.laws.pair_spec _ _ _).mp h with rfl|rfl
  · obtain ⟨b,k,d⟩ := c u ua z zθ r v va l
    exact ⟨b,k,add _ d⟩
  have eq : V.ordered u z = V.ordered w α := ((V.laws.pair_spec _ _ _).mp r).elim id id
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  obtain ⟨b,k,d⟩ := p _ va l
  exact ⟨b,k,add _ d⟩


end IU13B2.Dyadic.InternalTree.Loom
