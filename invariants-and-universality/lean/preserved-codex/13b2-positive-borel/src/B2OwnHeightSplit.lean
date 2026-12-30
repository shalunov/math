import B2OwnHeightFront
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


def laterSlot (V : ZFCModel.{0}) (n P Y : V.obj) :=
  ∀ k, V.mem k Y ↔ V.mem k n ∧ ¬∃ a, V.atPair P k a

theorem laterSlot.enumerate (a : V.mem n V.omega) (P : V.obj) :
    ∃ Y m q, laterSlot V n P Y ∧ V.mem m V.omega ∧ risingTuple V m Y q ∧ V.Onto q m Y := by
  obtain ⟨Y,l⟩ := V.cut n (V.env P) (fun s => ¬∃ y, V.atPair (s 1) (s 0) y) (by sets16410)
  have s : V.sub Y n := fun _ v => ((l _).mp v).1
  obtain ⟨m,q,d,p,u⟩ := ordinalAddresses (ord_mem V.omega_ord a) s (sub_bound s) a
  exact ⟨Y,m,q,l,d,p,u⟩

def spliceWord (V : ZFCModel.{0}) (P q t z : V.obj) :=
  ∀ x, V.mem x z ↔ V.mem x P ∨ ∃ j k y, x = V.ordered k y ∧ V.atPair q j k ∧ V.atPair t j y

theorem spliceWord.unique (p : spliceWord V P q t₀ z) (l : spliceWord V P q t₀ Z) : z = Z :=
  V.laws.ext _ _ (fun x => (p x).trans (l x).symm)

theorem frontPiece.split (p : frontPiece V z i P) (l : laterSlot V n P Y)
    (s : risingTuple V m Y q) (u : V.Onto q m Y) (d : risingTuple V n J z) :
    ∃ t, markedTuple V J i m t ∧ spliceWord V P q t z := by
  have r := s.widen (show V.sub Y n from fun _ a => ((l _).mp a).1)
  obtain ⟨t,v,_,e⟩ := r.sampleRows d
  refine ⟨t,⟨v.1,?_,v.2⟩,?_⟩
  · intro j a h
    rw [e _ a] at h
    obtain ⟨k,o⟩ := (l _).mp (s.1.2 _ a).1
    exact o ⟨_,p.edge.mpr ⟨(d.1.2 _ k).2,h⟩⟩
  intro x
  constructor
  · intro w
    obtain ⟨k,b,rfl⟩ := d.1.1 _ w
    by_cases h : ∃ y, V.atPair P k y
    · obtain ⟨y,f⟩ := h
      have eq := map_at d.1 (p.edge.mp f).1
      exact .inl (eq.symm ▸ f)
    obtain ⟨j,a,z⟩ := u _ ((l _).mpr ⟨b,h⟩)
    exact .inr ⟨j,k,_,rfl,z ▸ (s.1.2 _ a).2,(by rw [← z,← e _ a]; exact (v.1.2 _ a).2)⟩
  rintro (a|⟨j,k,y,rfl,b,c⟩)
  · exact ((p _).mp a).1
  have h := (pair_domain s.1 b).1
  have eq := e _ h
  rw [map_at s.1 b,map_at v.1 c] at eq
  rw [eq]
  exact (d.1.2 _ ((l _).mp (pair_domain s.1 b).2).1).2

end IU13B2.Dyadic.InternalTree.Loom
