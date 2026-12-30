import B2SubtreeAction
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


theorem subtreeImage (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (a : V.mem A X) (b : V.mem B X) (p : V.mem f X) (u : Elementary V A B f)
    (g : innerGround V A) (tb : V.isTrans B) (d : V.mem Q A)
    (r : V.mem i X) (l : V.Map i Q (V.app f Q))
    (s : ∀ x, V.mem x Q → V.app i x = V.app f x) :
    Elementary V (V.app j Q) (V.app j (V.app f Q)) (V.app j i) := by
  have t := innerEmbedding.ofFull e tx ty
  have z := g.lists
  have w := z.omega
  have v := t.shift a b p (innerEmbedding.ofFull u z.trans tb) w
  have h := actual_selected_omega_fixed e tx ty (tx _ a _ w)
  have k := actual_selected_omega_fixed u z.trans tb w
  have y := (e.mem_iff (tx _ a _ w) a).mpr w
  rw [h.1] at y
  have c : V.app (V.app j f) V.omega = V.omega := by
    have c' := t.entry a b p u.1 w
    rwa [h.1,k.1,h.1] at c'
  have small := z.trans _ w
  obtain ⟨l',t₀,_⟩ := fixedRestrict e tx ty a
  have ht := innerEmbedding.ofFull t₀ z.trans v.tx
  have fl : ∀ x, V.mem x V.omega → V.app (V.app j f) x = x := by
    intro x l
    have q := t.entry a b p u.1 (small _ l)
    rwa [h.2 _ l,k.2 _ l,h.2 _ l] at q
  have z' : chartLists V (V.app j A) :=
    ⟨v.tx,y,(t₀.transfer3 (chartInsert.form V) w w w).mp z.insert,z.ranges.down t₀ w⟩
  have q' := tx _ a _ d
  obtain ⟨f',m,eq⟩ := v.restrict (g.rules.move ht w) (g.tables.move ht w) y
    z'.internalFinite (v.finite z' c) fl ((e.mem_iff q' a).mpr d)
  have rr := t.part q' p r (by
    intro x y
    constructor
    · intro h
      have l' := (pair_domain l h).1
      exact ⟨l',by rw [← map_at l h,s _ l']; exact (u.1.2 _ (z.trans _ d _ l')).2⟩
    rintro ⟨xq,w⟩
    rw [← map_at u.1 w,← s _ xq]
    exact (l.2 _ xq).2)
  have act := t.entry a b p u.1 d
  rw [act] at m
  have m' := elementary_literal_map_image e tx ty q' (tx _ b _ (u.1.2 _ d).1) r l
  have eq' : f' = V.app j i := by
    apply V.map_ext m.1 m'
    intro x v'
    exact (eq x v').trans (map_at v.map ((rr _ _).mp (m'.2 _ v').2).2)
  exact eq' ▸ m

end IU13B2.Dyadic.InternalTree.Loom
