import B2FixedTreeClosure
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

theorem fixedClosed.seeds (p : fixedClosed V X Q)
    (a : V.isTrans X) (b : V.isTrans Q) (qx : V.mem Q X)
    (w : V.mem V.omega Q) (k : V.mem κ Q) (u : seedClosed V κ X) :
    seedClosed V κ Q := by
  intro n D nw t
  obtain ⟨r,h⟩ := u n D nw t
  obtain ⟨C,i,g⟩ := p.1 _ (b _ w _ nw) _ k
  have m x (y : V.mem x D) := g _ (r _ y) ((t _).mp y)
  refine ⟨fun _ y => b _ i _ (m _ y),?_⟩
  intro f s
  refine p.2 _ i _ (h _ (fixedMapUp (a _ qx) s)) ?_ ?_
  · intro t' l
    obtain ⟨x,y,rfl⟩ := s.1 t' l
    exact ⟨_,_,rfl,m _ y,(s.2 _ y).1⟩
  rintro x y r₁ _ z r₂ rfl
  exact (map_at s r₂).symm.trans (map_at s r₁)

theorem fixedClosed.labels (p : fixedClosed V X Q)
    (b : V.isTrans Q) (w : V.mem V.omega Q) (s : V.mem ℓ Q)
    (u : V.sub I X) (v : ∀ x, V.mem x I → ∃ n, V.mem n V.omega ∧ V.Map x n ℓ) :
    V.sub I Q := by
  intro x y
  obtain ⟨n,r,h⟩ := v _ y
  obtain ⟨C,i,g⟩ := p.1 _ (b _ w _ r) _ s
  exact b _ i _ (g _ (u _ y) h)

theorem fixedLevels.closed (p : fixedLevels V L I J U F Q L')
    (c : fixedClosed V (V.app L V.empty) Q) (w : V.mem V.omega Q)
    (iw : V.mem i V.omega) :
    fixedClosed V (V.app L i) (V.app L' i) ∧ V.mem V.omega (V.app L' i) := by
  have d := p.frame.diagram
  have z := V.laws.infinity.1.1
  have q := p.inside _ z
  rw [p.start] at q
  have h := p.frame.root i iw
  obtain ⟨j,v⟩ := d.arrow _ _ z iw h
  have e := d.admissible _ _ _ z iw h v
  have x := d.ranks _ z
  have y := d.ranks _ iw
  have r := c.image e x y q
  have l := (e.mem_iff (x _ q _ w) q).mpr w
  have t := p.value _ _ _ z iw h v
  rw [p.start] at t
  rw [t] at r l
  rw [(actual_selected_omega_fixed e x y (x _ q _ w)).1] at l
  exact ⟨r,l⟩

end IU13B2.Dyadic.InternalTree.Loom
