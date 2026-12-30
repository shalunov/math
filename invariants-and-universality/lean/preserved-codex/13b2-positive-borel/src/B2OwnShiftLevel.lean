import B2OwnShiftBits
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



def delayAt (V : ZFCModel.{0}) (ξ X y z n f : V.obj) :=
  V.Map f n ξ ∧ (n = V.empty ∨ ∃ k g, V.mem k n ∧ n = V.succ k ∧ V.Map g k ξ ∧
    V.sub g f ∧ sectionEntry V X y z k g)

theorem delayedTree.level (h : delayedTree V ξ X Y) (d : DropBit V x z)
    (w : V.mem n V.omega) :
    sectionEntry V Y x y n f ↔ delayAt V ξ X y z n f := by
  constructor
  · rintro ⟨a,b,_,_,_,r,t,rfl,rfl,rfl,o⟩
    obtain ⟨_,_,_,m,l⟩ := (h _ _ _ _).mp o
    refine ⟨m,?_⟩
    rcases l with e|⟨k,u,v,g,q,p,s,l,m₁,r₁,t₁⟩
    · exact .inl e
    exact .inr ⟨k,g,q,p,m₁,r₁,_,_,_,_,_,(t.earlier q w).mp s,
      (r.offset d q w).mp l,rfl,rfl,rfl,t₁⟩
  rintro ⟨m,o⟩
  obtain ⟨a,r⟩ := observe_prefix V x n
  obtain ⟨b,t⟩ := observe_prefix V y n
  refine ⟨_,_,_,_,_,r,t,rfl,rfl,rfl,(h _ _ _ _).mpr ⟨w,fun i u => ((r i).mp u).1,
    fun i u => ((t i).mp u).1,m,?_⟩⟩
  rcases o with e|⟨k,g,q,p,m₁,r₁,_,_,_,_,_,s,l,rfl,rfl,rfl,t₁⟩
  · exact .inl e
  exact .inr ⟨_,_,_,_,q,p,(t.earlier q w).mpr s,(r.offset d q w).mpr l,m₁,r₁,t₁⟩

theorem delayAt.inside (l : V.Map G₁ k ξ) (r : V.Map f n ξ) (m : V.Map H A ξ)
    (p : V.sub G₁ H) (q : V.sub f H) (b : V.sub k n) : V.sub G₁ f := by
  intro j u
  obtain ⟨i,t,rfl⟩ := l.1 _ u
  have v := (r.2 _ (b _ t)).2
  have e := (map_at m (p _ u)).symm.trans (map_at m (q _ v))
  rw [e]
  exact v

end IU13B2.Dyadic.InternalTree.Loom
