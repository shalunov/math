import B2RebaseFix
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



def partialTable (V : ZFCModel.{0}) (E C I : V.obj) :=
  (∀ z, V.mem z E → ∃ i y, z = V.ordered i y ∧ V.mem i C ∧ V.sub y I) ∧
  (∀ i, V.mem i C → ∃ y, V.atPair E i y ∧ ∀ w, V.atPair E i w → w = y)

theorem partialTable.ticket (V : ZFCModel.{0}) (e c i : Nat) :
    relativeTicket V (fun _ s => partialTable V (s e) (s c) (s i)) := by
  unfold partialTable
  have same : ∀ i j k, relativeTicket V (fun _ s => ∀ w, V.atPair (s i) (s j) w → w = s k) := by
    intro a b c
    refine (relativeTicket.eachEdge a (C:=fun _ s x y => x = s b → y = s c)
      ((relativeTicket.eq _ _ _).imp (relativeTicket.eq _ _ _))).congr ?_
    intro X s
    exact ⟨fun u _ h => u _ _ h rfl,fun u _ _ h e => u _ (e ▸ h)⟩
  repeat' first | apply same | apply relativeTicket.sub | apply relativeTicket.output |
    apply relativeTicket.both | apply relativeTicket.inside | apply relativeTicket.mem |
    apply relativeTicket.unpair

theorem partialTable.ofMap (h : V.Map E D (V.power I)) : partialTable V E D I := by
  constructor
  · intro z m
    obtain ⟨i,t,rfl⟩ := h.1 _ m
    exact ⟨_,_,rfl,t,(V.laws.power_spec _ _).mp (h.2 _ t).1⟩
  intro i t
  exact ⟨_,(h.2 _ t).2,fun _ u => (map_at h u).symm⟩

theorem partialTable.map (h : partialTable V E D I) : V.Map E D (V.power I) := by
  have r : ∀ i, V.mem i D → ∃ y, V.atPair E i y ∧ ∀ w, V.atPair E i w → w = y := h.2
  have u : ∀ i y, V.atPair E i y → V.mem i D ∧ V.mem y (V.power I) := by
    intro i y l
    obtain ⟨a,b,z,v,w⟩ := h.1 _ l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) z
    exact ⟨v,(V.laws.power_spec _ _).mpr w⟩
  obtain ⟨R,z⟩ := V.relate D (V.power I) (V.env E)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel D (V.power I) R (fun i y => V.atPair E i y) at z
  obtain ⟨f,m,w⟩ := select z (by
    intro i v
    obtain ⟨y,t,_⟩ := r _ v
    exact ⟨_,(u _ _ t).2,t⟩)
  suffices E = f from this.symm ▸ m
  apply V.laws.ext
  intro x
  constructor
  · intro b
    obtain ⟨i,y,rfl,v,_⟩ := h.1 _ b
    obtain ⟨_,_,t⟩ := r _ v
    have e := (t _ b).trans (t _ (w _ v)).symm
    rw [e]
    exact (m.2 _ v).2
  intro b
  obtain ⟨i,v,rfl⟩ := m.1 _ b
  exact w _ v

end IU13B2.Dyadic.InternalTree.Loom
