import B2OwnClubAddress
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


theorem clubCode.wide (c : clubCode V κ f D B) (h : Inaccessible V κ) : wideMark V κ f B := by
  refine ⟨fun _ l => ((c _).mp l).1,(c _).mpr ⟨h.2.1,.inl rfl⟩,
    fun _ a b d e => (c _).mpr ⟨a,.inr (.inl ⟨b,d,e⟩)⟩,?_⟩
  intro y w
  rcases ((c _).mp w).2 with e|⟨l,_,g⟩|⟨x,n,z,b,H,m,nw,_,rfl,_,_,p,r,q,⟨t,k,s⟩,_⟩
  · exact .inl e
  · exact .inr ⟨l,.inl g⟩
  have sw := V.laws.infinity.1.2 _ nw
  have v := at_top V n
  have u := p.before (sharp_tag_natural V 1) h.1.1 sw r n nw v
  obtain ⟨F,g⟩ := r.2.2 n v _ rfl _ _ _ k (r.map.2 _ (below_top v)).2 q
  rw [map_at p.1.1 k] at u
  exact .inr ⟨p.above sw (V.succ_ne _) r q,.inr ⟨_,_,_,(pair_domain p.1.1 k).2,s,u,g⟩⟩

theorem digitWord.notClosed (p : digitWord V κ V.omega (V.succ n) z)
    (o : V.Ordinal κ) (nw : V.mem n V.omega)
    (s : indexTape V κ V.empty (V.succ V.empty) (V.succ n) z H)
    (c : V.atPair H (V.succ n) y) : ¬shiftClosed V y := by
  have b := at_top V n
  have w := V.laws.infinity.1.2 _ nw
  have l := p.before (sharp_tag_natural V 1) o w s n nw b
  obtain ⟨f,g⟩ := s.step w p.1.1 b
  rw [map_at s.map c] at g
  have e : V.mem V.empty (V.app H n) := by
    rcases omega_split nw with rfl|⟨k,kw,rfl⟩
    · rw [map_at s.map s.2.1]
      exact at_top _ _
    have k' := below_top (M := V) (at_top V k)
    have y := p.2 _ _ (p.1.1.2 _ k').2
    obtain ⟨_,r⟩ := s.step w p.1.1 k'
    exact r.2.1.1 _ (o.2.1 _ (p.1.1.2 _ k').1 _ y.1 _ V.laws.infinity.1.1)
  have v : V.mem (V.app z n) y := by
    have d := g.lower e
    have eq : V.app f V.empty = V.app z n := V.laws.ext _ _ fun t =>
      ⟨fun a => (d.2.2 _ a).resolve_right (fun ⟨_,x,_⟩ => V.laws.empty_spec _ x),d.1 _⟩
    exact eq ▸ (g.1.2 _ e).1
  intro r
  obtain ⟨_,a,_,q⟩ := r _ v _ (g.2.1.1 _ l)
  exact not_self ((g.unique q (ord_mem o (s.map.2 _ (below_top b)).1)).symm ▸ a)

end IU13B2.Dyadic.InternalTree.Loom
