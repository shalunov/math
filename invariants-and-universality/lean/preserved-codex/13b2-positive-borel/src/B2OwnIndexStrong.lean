import B2OwnIndexDetect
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


theorem markTower.unbounded (h : markTower V κ B F X) (r : V.sub J κ)
    (s : V.AtMost κ J) (t : V.mem a κ) : ∃ j, V.mem j J ∧ V.mem a j := by
  by_contra no
  obtain ⟨f,m,u⟩ := s
  apply smaller h.regular.1 (h.next t)
  refine ⟨f,⟨m.1,?_⟩,u⟩
  intro x p
  have q := m.2 _ p
  refine ⟨(V.mem_succ _ _).mpr ?_,q.2⟩
  rcases h.regular.1.1.2.2 _ _ (r _ q.1) t with e|e|e
  · exact .inr e
  · exact .inl e
  exact (no ⟨_,q.1,e⟩).elim

theorem sizeKappaGood.strongLimit (s : sizeKappaGood V κ) (k : V.Card κ)
    (w : V.mem V.omega κ) (d : V.mem α κ) : ¬V.AtMost κ (V.power α) := by
  rintro ⟨f,m,l⟩
  obtain ⟨B,c⟩ := packedBit.build V κ α f
  obtain ⟨X,J,p,r⟩ := s B (fun _ v => ((c _).mp v).1)
  obtain ⟨F,t,u⟩ := p.level
  have h : markTower V κ B F X := ⟨s.regular k w,w,t,u⟩
  obtain ⟨i,q,g⟩ := h.unbounded p.ordinals r d
  have a := p.ordinals _ q
  obtain ⟨j,v,e⟩ := h.unbounded p.ordinals r a
  have b := p.ordinals _ v
  have z := k.1.2.1 _ b _ e _ g
  apply not_self (x := i)
  suffices i = j by exact this.symm ▸ e
  apply l _ _ a b
  apply V.laws.ext
  intro x
  by_cases y : V.mem x α
  · have t' := (ord_mem k.1 a).1 _ g _ y
    exact (h.bit m d c a (h.closed a (p.cuts _ q)) g y).trans
      ((p.sees k.1 q v e t').trans (h.bit m d c b (h.closed b (p.cuts _ v)) z y).symm)
  exact ⟨fun n => (y (((V.laws.power_spec _ _).mp (m.2 _ a).1) _ n)).elim,
    fun n => (y (((V.laws.power_spec _ _).mp (m.2 _ b).1) _ n)).elim⟩

theorem sizeKappaGood.inaccessible (s : sizeKappaGood V κ) (k : V.Card κ)
    (w : V.mem V.omega κ) : Inaccessible V κ := by
  refine ⟨k,w,s.regular k w,?_⟩
  intro a d
  obtain ⟨b,_,r,z⟩ := V.below_cardinal k (s.strongLimit k w d)
  exact ⟨b,r,z⟩

end IU13B2.Dyadic.InternalTree.Loom
