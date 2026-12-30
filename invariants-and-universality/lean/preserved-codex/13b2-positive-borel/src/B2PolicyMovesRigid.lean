import B2PolicyMovesSelected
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


theorem subtreeQuotient.sameCollapse {i' p' : V.obj}
    (u : subtreeQuotient V X T i I K E F W q) (t : V.isTrans T)
    (v : subtreeQuotient V X B i' I K E F L p') (b : V.isTrans B) :
    W = L ∧ T = B ∧ q = p' := by
  have e := V.laws.ext _ _ (fun z =>
    Iff.intro (u.classes.extends v.classes z) (v.classes.extends u.classes z))
  subst L
  obtain ⟨R,r⟩ := V.relate W W (V.env q)
    (fun s => ∃ x y, V.atPair (s 2) (s 0) x ∧ V.atPair (s 2) (s 1) y ∧ V.mem y x)
    (by sets16410)
  change V.Rel W W R (fun a d => ∃ x y, V.atPair q a x ∧ V.atPair q d y ∧ V.mem y x) at r
  have read (x y) (a : V.mem x W) (d : V.mem y W) :
      V.atPair R x y ↔ V.mem (V.app q y) (V.app q x) := by
    rw [r.2 _ _ a d]
    exact ⟨fun ⟨_,_,m,n,h⟩ => by rwa [map_at u.map m,map_at u.map n],
      fun h => ⟨_,_,(u.map.2 _ a).2,(u.map.2 _ d).2,h⟩⟩
  have code : ordinalCode V W R B p' :=
    ⟨v.map,v.onto,r.1,fun _ _ a d => (read _ _ a d).trans ((u.rule d a).symm.trans (v.rule d a))⟩
  have dec : stageDecoding V W R W T q := by
    refine ⟨fun _ z => z,u.map,t,?_,fun _ z _ => z,?_⟩
    · intro y m
      obtain ⟨x,d,rfl⟩ := u.onto _ m
      exact ⟨_,d,(u.map.2 _ d).2⟩
    intro x a y _ g z d
    obtain ⟨s',m,rfl⟩ := u.onto _ d
    rw [← map_at u.map g]
    refine ⟨fun h => ⟨_,m,(read _ _ a m).mpr h,(u.map.2 _ m).2⟩,?_⟩
    rintro ⟨w,l,n,o⟩
    rw [← map_at u.map o]
    exact (read _ _ a l).mp n
  exact ⟨rfl,(dec.restore code b).2⟩

end IU13B2.Dyadic.InternalTree.Loom
