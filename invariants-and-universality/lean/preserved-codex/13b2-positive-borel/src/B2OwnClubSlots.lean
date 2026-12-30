import B2OwnClubRegressive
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


theorem omegaOneGood.slots (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (v : levels V κ H) :
    ∃ e, V.Map e (V.app H κ) κ ∧ V.InjOn e (V.app H κ) ∧
      ∀ x, V.mem x (V.app H κ) → V.mem V.omega (V.app e x) ∧ shiftClosed V (V.app e x) := by
  obtain ⟨I,q⟩ := V.cut κ (V.env V.omega)
    (fun s => V.mem (s 1) (s 0) ∧ shiftClosed V (s 0))
    (by unfold shiftClosed shiftGraph shiftRow; sets16410)
  change ∀ x, V.mem x I ↔ V.mem x κ ∧ V.mem V.omega x ∧ shiftClosed V x at q
  have o := h.1.1
  have u : V.sub I κ := fun _ r => ((q _).mp r).1
  have l : V.AtMost κ I := by
    by_contra a
    obtain ⟨α,_,r,w⟩ := V.below_cardinal h.1 a
    obtain ⟨_,eq⟩ := V.relate I κ (V.env V.omega) (fun s => s 1 = s 0) (by sets16410)
    obtain ⟨f,m,t⟩ := select eq (fun x k => ⟨x,u x k,rfl⟩)
    obtain ⟨β,b,g⟩ := regularSmallImage h.2.2.1 r w m
    have z (x) (k : V.mem x I) : V.mem x β := (show x = V.app f x from (t x k).symm).symm ▸ g _ k
    rcases o.2.2 _ _ h.2.1 b with y|y|y
    · obtain ⟨i,k,s,c⟩ := p.above h b
      exact not_self (o.2.1 _ b _ (z i ((q _).mpr ⟨k,y.symm ▸ s,c⟩)) _ s)
    · obtain ⟨i,k,s,c⟩ := p.above h b
      exact not_self (o.2.1 _ b _ (z i ((q _).mpr ⟨k,o.2.1 _ k _ s _ y,c⟩)) _ s)
    obtain ⟨i,k,s,c⟩ := p.above h h.2.1
    exact not_self (o.2.1 _ b _ (z i ((q _).mpr ⟨k,s,c⟩)) _ (o.2.1 _ k _ s _ y))
  obtain ⟨f,m,i,t⟩ := inaccessible_rank_enumeration h v
  obtain ⟨g,w,j,_⟩ := V.inverse m i t
  obtain ⟨e,d,a⟩ := V.trans (show V.AtMost (V.app H κ) κ from ⟨g,w,j⟩) l
  exact ⟨e,⟨d.1,fun _ k => ⟨u _ (d.2 _ k).1,(d.2 _ k).2⟩⟩,a,
    fun _ k => ((q _).mp (d.2 _ k).1).2⟩

end IU13B2.Dyadic.InternalTree.Loom
