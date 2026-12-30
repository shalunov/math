import B2DecodeExist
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



def ordinalCode (V : ZFCModel.{0}) (a E B p : V.obj) :=
  V.Map p a B ∧ V.Onto p a B ∧
  V.Rel a a E (fun i j => V.mem (V.app p j) (V.app p i))

theorem ordinalCode.exists (s' : V.AtMost B a) (w : ∃ x, V.mem x B) :
    ∃ E p, ordinalCode V a E B p := by
  obtain ⟨p,m,t⟩ := V.onto_of_small s' w
  obtain ⟨E,r⟩ := V.relate a a (V.env p)
    (fun s => ∃ x y, V.atPair (s 2) (s 0) x ∧ V.atPair (s 2) (s 1) y ∧ V.mem y x)
    (by sets16410)
  change V.Rel a a E (fun i j => ∃ x y, V.atPair p i x ∧ V.atPair p j y ∧ V.mem y x) at r
  refine ⟨_,_,m,t,r.1,?_⟩
  intro i j u v
  rw [r.2 _ _ u v]
  constructor
  · rintro ⟨x,y,x₁,y₁,h⟩
    rwa [map_at m x₁,map_at m y₁]
  exact fun h => ⟨_,_,(m.2 _ u).2,(m.2 _ v).2,h⟩

theorem stageDecoding.restoreAt (d : stageDecoding V a E A B f)
    (q : ordinalCode V a E Y p) (t : V.isTrans Y)
    (x : V.mem i a)
    (ih : ∀ j, V.mem j a → V.mem (V.app p j) (V.app p i) → V.atPair f j (V.app p j)) :
    V.atPair f i (V.app p i) := by
  have h : V.mem i A := d.2.2.2.2.1 _ x (fun j v e =>
    (pair_domain d.2.1 (ih _ v ((q.2.2.2 _ _ x v).mp e))).1)
  have g := d.2.1.2 _ h
  suffices V.app f i = V.app p i from this ▸ g.2
  apply V.laws.ext
  intro y
  constructor
  · intro u
    obtain ⟨j,v,r,w⟩ := (d.2.2.2.2.2 _ h _ g.1 g.2 _ (d.2.2.1 _ g.1 _ u)).mp u
    have a' := (q.2.2.2 _ _ x (d.1 _ v)).mp r
    rwa [← map_at d.2.1 w, map_at d.2.1 (ih _ (d.1 _ v) a')]
  intro u
  obtain ⟨j,v,rfl⟩ := q.2.1 _ (t _ (q.1.2 _ x).1 _ u)
  have a' := ih _ v u
  have z := pair_domain d.2.1 a'
  exact (d.2.2.2.2.2 _ h _ g.1 g.2 _ z.2).mpr ⟨_,z.1,(q.2.2.2 _ _ x v).mpr u,a'⟩

end IU13B2.Dyadic.InternalTree.Loom
