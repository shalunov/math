import B2SectionLocalJoin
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


def sameImage (V : ZFCModel.{0}) (B B' e g : V.obj) :=
  ∀ x, (∃ z, V.mem z B ∧ V.atPair e z x) ↔ (∃ z, V.mem z B' ∧ V.atPair g z x)

variable {B' : V.obj}
theorem sameImage.rigid (q : sameImage V B B' e j)
    (v : innerEmbedding V X T e) (w : innerEmbedding V Y U j)
    (x₀ : V.mem B X) (y₀ : V.mem B' Y)
    (a : V.isTrans B) (b : V.isTrans B') :
    B = B' ∧ ∀ z, V.mem z B → V.app e z = V.app j z := by
  have l := v.tx _ x₀
  have r := w.tx _ y₀
  obtain ⟨D,d⟩ := V.cut B (push B' (push e (V.env j)))
    (fun s => ¬(V.mem (s 0) (s 1) ∧ ∃ t, V.atPair (s 2) (s 0) t ∧ V.atPair (s 3) (s 0) t))
    (by int16410)
  change ∀ z, V.mem z D ↔ V.mem z B ∧ ¬(V.mem z B' ∧ ∃ t, V.atPair e z t ∧ V.atPair j z t) at d
  have f (z) (i : V.mem z B) : V.mem z B' ∧ V.app e z = V.app j z := by
    suffices ¬ V.mem z D by
      obtain ⟨m,t,k,g⟩ := Classical.byContradiction fun no => this ((d _).mpr ⟨i,no⟩)
      exact ⟨m,(map_at v.map k).trans (map_at w.map g).symm⟩
    intro z₀
    obtain ⟨x,xd,xl⟩ := V.laws.foundation D (nonempty_set z₀)
    obtain ⟨xm,no⟩ := (d _).mp xd
    obtain ⟨y,ym,yx⟩ := (q _).mp ⟨_,xm,(v.map.2 _ (l _ xm)).2⟩
    have ey := map_at w.map yx
    have past {p} (px : V.mem p x) : V.mem p B' ∧ V.app j p = V.app e p := by
      have h := a _ xm _ px
      have ok : V.mem p B' ∧ ∃ t, V.atPair e p t ∧ V.atPair j p t :=
        Classical.byContradiction fun n => xl _ px ((d _).mpr ⟨h,n⟩)
      obtain ⟨m,t,g,k⟩ := ok
      exact ⟨m,(map_at w.map k).trans (map_at v.map g).symm⟩
    have eq : x = y := by
      apply V.laws.ext
      intro p
      constructor
      · intro c
        obtain ⟨pb,pe⟩ := past c
        apply (w.member (r _ pb) (r _ ym)).mp
        rw [pe,ey]
        exact (v.member (l _ (a _ xm _ c)) (l _ xm)).mpr c
      intro py
      have pm := r _ (b _ ym _ py)
      obtain ⟨u,um,up⟩ := (q _).mpr ⟨_,b _ ym _ py,(w.map.2 _ pm).2⟩
      have ux := (v.member (l _ um) (l _ xm)).mp (by
        rw [map_at v.map up,← ey]
        exact (w.member pm (r _ ym)).mpr py)
      have uh := past ux
      rwa [← w.inj _ _ (r _ uh.1) pm (uh.2.trans (map_at v.map up))]
    subst y
    exact no ⟨ym,_,(v.map.2 _ (l _ xm)).2,yx⟩
  refine ⟨V.laws.ext _ _ (fun x => ⟨fun i => (f _ i).1,?_⟩),fun _ i => (f _ i).2⟩
  intro i
  obtain ⟨z,m,g⟩ := (q _).mpr ⟨_,i,(w.map.2 _ (r _ i)).2⟩
  have t := f _ m
  rwa [← w.inj _ _ (r _ t.1) (r _ i) (t.2.symm.trans (map_at v.map g))]

end IU13B2.Dyadic.InternalTree.Loom
