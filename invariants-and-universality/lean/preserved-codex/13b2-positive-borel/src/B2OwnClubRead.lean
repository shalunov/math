import B2OwnClubBoth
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


theorem clubCode.read (c : clubCode V κ f D B) (o : V.Ordinal κ) (w : V.mem n V.omega)
    (ne : n ≠ V.empty) (m : V.Map z n κ)
    (r : prefixWord V κ V.empty x n z b) (p : digitWord V κ V.omega (V.succ n) b)
    (l : ∀ t i, V.atPair z t i → closesGraph V f i)
    (t : indexTape V κ V.empty (V.succ V.empty) (V.succ n) b H) :
    V.mem (V.app H (V.succ n)) B ↔ V.atPair D x z := by
  have u := V.laws.infinity.1.2 _ w
  obtain ⟨a,v⟩ := t.map.2 _ (at_top _ _)
  rw [c]
  constructor
  · rintro ⟨_,eq|⟨_,s,_⟩|⟨y,j,Z,d,L,i,jw,_,rfl,m',r',q,l',v',_,e⟩⟩
    · exact (not_self (eq ▸ p.above u (V.succ_ne n) t v)).elim
    · exact (p.notClosed o w t v s).elim
    obtain ⟨_,e',a⟩ := p.equal q (sharp_tag_natural V 1) (sharp_tag_natural V 1) o u
      (V.laws.infinity.1.2 _ jw) t l' v v'
    subst d
    obtain ⟨rfl,rfl⟩ := r.inject r' w jw e' m m'
    exact e
  intro e
  refine ⟨a,.inr (.inr ⟨x,n,z,b,H,_,w,ne,rfl,m,r,p,t,v,?_,e⟩)⟩
  obtain ⟨k,_,rfl⟩ := (omega_split w).resolve_left ne
  have d := (m.2 k (at_top _ _)).2
  exact ⟨_,r.2.2 _ _ d _ rfl,l _ _ d⟩

end IU13B2.Dyadic.InternalTree.Loom
