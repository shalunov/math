import B2FixedTreeWitness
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

def fixedPure (V : ZFCModel.{0}) (K : V.obj) :=
  ∀ f, V.mem f K → ∀ t, V.mem t f → ∃ i y, t = V.ordered i y

theorem fixedPure.move (h : fixedPure V K) (e : Elementary V X Y j)
    (a : V.isTrans X) (b : V.isTrans Y) (k : V.mem K X) : fixedPure V (V.app j K) := by
  have t : relativeTicket V (fun _ s => fixedPure V (s 0)) := by
    unfold fixedPure
    apply relativeTicket.inside
    apply relativeTicket.inside
    apply relativeTicket.isPair
  exact (t.move (s:=fun _ => K) e a b 1 k (fun _ _ => k)).mp h

theorem fixedProjection.unique {r t : V.obj} (u : fixedProjection V r t i)
    (v : fixedProjection V r t k) (p : fixedPure V K) (b : V.mem i K) (c : V.mem k K) :
    i = k := by
  apply V.laws.ext
  intro z
  constructor
  · intro w
    obtain ⟨x,y,rfl⟩ := p i b z w
    obtain ⟨l,o,q⟩ := u.1 _ _ w
    exact v.2 _ _ o _ _ q rfl
  intro w
  obtain ⟨x,y,rfl⟩ := p k c z w
  obtain ⟨l,o,q⟩ := v.1 _ _ w
  exact u.2 _ _ o _ _ q rfl

theorem fixedProjection.ofPosition {r s t : V.obj}
    (p : SeedPosition V s t r) (m : V.Map r n k)
    (a : V.Map s n ℓ) (b : V.Map t k ℓ) : fixedProjection V r t s := by
  constructor
  · intro x y h
    have q := (m.2 _ (pair_domain a h).1).2
    obtain ⟨i,u,v⟩ := (p _ _).mp q
    rw [← map_at a h,map_at a u]
    exact ⟨_,q,v⟩
  rintro x j w _ y v rfl
  obtain ⟨z,g,u⟩ := (p _ _).mp w
  rw [← map_at b v,map_at b u]
  exact g

theorem fixedExtract.read {g r s t : V.obj}
    (h : fixedExtract V K f g r s t y)
    (p : fixedPure V K) (a : V.mem i K) (b : V.mem k K)
    (u : fixedProjection V r t i) (v : fixedProjection V s t k)
    (m : V.Map f D A) (n : V.Map g B A) :
    V.mem y (V.app f i) ∧ ¬ V.mem y (V.app g k) := by
  obtain ⟨i',i₁,r₁,x,g₁,k',k₁,s₁,z,g₂,u',v'⟩ := h
  rw [u.unique r₁ p a i₁,v.unique s₁ p b k₁,map_at m g₁,map_at n g₂]
  exact ⟨u',v'⟩

end IU13B2.Dyadic.InternalTree.Loom
