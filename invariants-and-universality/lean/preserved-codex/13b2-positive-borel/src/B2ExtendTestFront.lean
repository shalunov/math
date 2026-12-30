import B2ExtendTestClosed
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


theorem frontBlock.unique (u : frontBlock V U P D F) (t : frontBlock V U P D B)
    (o : V.sub n m) (a : codes V n X U) (c : codes V m X P) : F = B := by
  apply V.laws.ext
  intro y
  have same (l : V.mem y P) : V.mem y F ↔ V.mem y B := by
    obtain ⟨x,w,h⟩ := chartRestrict ((c _).mp l) o (fun _ k => k)
    have p := frontBlock.sub w ((c _).mp l) o h
    have s := (a _).mpr w
    exact (u.2.2 _ _ s l p).symm.trans (t.2.2 _ _ s l p)
  exact ⟨fun l => (same (u.2.1 _ l)).mp l,fun l => (same (t.2.1 _ l)).mpr l⟩

def pairedRelation (V : ZFCModel.{0}) (n X Y U W D E : V.obj) :=
  ∀ H, IU13B1.Large.Closed V n X Y U W H → V.atPair H D E

theorem pairedRelation.front (h : pairedRelation V n X Y U W D E)
    (o : V.sub n m) (a : codes V n X U) (b : codes V n Y W)
    (c : codes V m X P) (d : codes V m Y Q) :
    ∃ F G, frontBlock V U P D F ∧ frontBlock V W Q E G ∧ pairedRelation V m X Y P Q F G := by
  have work {H} (g : IU13B1.Large.Closed V m X Y P Q H) :
      ∃ F G, V.atPair H F G ∧ frontBlock V U P D F ∧ frontBlock V W Q E G := by
    obtain ⟨R,r⟩ := frontAlgebra.make V U W P Q H
    exact (r _ _).mp (h _ (r.closed o a b c d g))
  obtain ⟨H,y⟩ := V.cartesian (V.power P) (V.power Q)
  have z {f g} (p : V.sub f P) (q : V.sub g Q) : V.atPair H f g :=
    (y _).mpr ⟨_,_,(V.laws.power_spec _ _).mpr p,(V.laws.power_spec _ _).mpr q,rfl⟩
  have k : IU13B1.Large.Closed V m X Y P Q H := by
    constructor
    · rintro _ _ _ _ _ _ (⟨l,r⟩|⟨l,r⟩) <;>
        exact z (fun _ e => ((l _).mp e).1) (fun _ e => ((r _).mp e).1)
    · intro _ _ _ _ _ l r
      exact z (fun _ e => ((l _).mp e).1) (fun _ e => ((r _).mp e).1)
    · intro f g _ _ t _ _ _ l r
      obtain ⟨_,_,u,v,w⟩ := (y _).mp t
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) w
      exact z (fun _ e => (V.laws.power_spec _ _).mp u _ ((l _).mp e).1)
        (fun _ e => (V.laws.power_spec _ _).mp v _ ((r _).mp e).1)
    intro _ _ _ _ _ _ _ l r
    exact z (fun _ e => (c _).mpr ((l _).mp e).choose_spec.2.1)
      (fun _ e => (d _).mpr ((r _).mp e).choose_spec.2.1)
  obtain ⟨F,G,_,l,r⟩ := work k
  refine ⟨_,_,l,r,fun H' t => ?_⟩
  obtain ⟨F',G',j,l',r'⟩ := work t
  rwa [l.unique l' o a c,r.unique r' o b d]

end IU13B2.Dyadic.InternalTree.Loom
