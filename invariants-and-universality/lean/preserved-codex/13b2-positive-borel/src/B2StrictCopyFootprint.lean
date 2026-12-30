import B2StrictCopyRead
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


variable {g₁ : V.obj}

theorem comparedSpan.footprint (d : comparedSpan V X B j K I e A T p i g₁)
    (u : selectedSupport V X B j K Y N e I ℓ) :
    ∃ J, (∀ z, V.mem z J ↔ ∃ a, V.mem a I ∧ z = V.app p (V.app e a)) ∧
      V.sub J T ∧ NominalSpan V X T i J := by
  obtain ⟨J,t⟩ := V.cut T (push I (push p (V.env e)))
    (fun s => ∃ a, V.mem a (s 1) ∧ ∃ z, V.atPair (s 3) a z ∧ V.atPair (s 2) z (s 0)) (by sets16410)
  change ∀ z, V.mem z J ↔ V.mem z T ∧ ∃ a, V.mem a I ∧ ∃ b, V.atPair e a b ∧ V.atPair p b z at t
  have ok (a) (l : V.mem a I) : V.mem (V.app p (V.app e a)) J :=
    (t _).mpr ⟨(d.collapse.map.2 _ (d.labels _ l)).1,_,l,_,
      (u.image.1.2 _ (u.issuer.trans _ u.names _ l)).2,(d.collapse.map.2 _ (d.labels _ l)).2⟩
  refine ⟨J,?_,fun _ z => ((t _).mp z).1,?_⟩
  · intro z
    constructor
    · intro h
      obtain ⟨_,a,l,b,c,v⟩ := (t _).mp h
      exact ⟨a,l,by rw [map_at u.image.1 c,map_at d.collapse.map v]⟩
    rintro ⟨_,l,rfl⟩
    exact ok _ l
  intro x m
  obtain ⟨f,l,D,g,c,a,r,y⟩ := d.represent m
  have q := elementary_literal_map_image u.arrow u.source.trans u.high.trans u.domain g l c
  have z := (d.contains l r y (fun _ h => (map_at q h).symm.trans (map_at q y))).2
  rw [d.inverse m] at z
  refine .inr ⟨_,_,l,ok _ r,(d.collapse.map.2 _ (d.labels _ r)).1,z,?_⟩
  intro b s'
  have h₀ := (d.forward.map.2 _ l).1
  have tm := d.strict.trans
  have m₀ := (sharp_ambient_ordered_mem_fields tm (tm _ h₀ _ s')).2
  have v₀ := (d.returnMap.readPair h₀ (d.collapse.map.2 _ (d.labels _ r)).1 m₀).mpr s'
  rw [d.arrows _ l,d.read _ (d.labels _ r)] at v₀
  exact d.returnMap.inj _ _ m₀ m ((map_at q v₀).symm.trans (map_at q y))

end IU13B2.Dyadic.InternalTree.Loom
