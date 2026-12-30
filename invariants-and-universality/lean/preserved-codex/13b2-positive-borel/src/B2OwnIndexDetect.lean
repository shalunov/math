import B2OwnIndexIntervals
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


def seesBit (V : ZFCModel.{0}) (X B i a : V.obj) :=
  ∃ y, V.mem y X ∧ V.mem y B ∧ ∃ g, V.mem g X ∧ shiftGraph V i a y g

theorem markTower.bit (h : markTower V κ B F X)
    (m : V.Map f κ (V.power α)) (d : V.mem α κ)
    (c : ∀ y, V.mem y B ↔ V.mem y κ ∧ packedBit V κ α f y)
    (r : V.mem i κ) (k : shiftClosed V i) (v : V.mem α i) (t : V.mem a α) :
    V.mem a (V.app f i) ↔ seesBit V X B i a := by
  have o := h.regular.1.1
  constructor
  · intro p
    obtain ⟨y,b,q,g,e,n⟩ := h.total r _ (o.1 _ d _ t)
    exact ⟨y,b,(c y).mpr ⟨(h.ord q).mp b,i,r,k,v,a,t,⟨_,(m.2 _ r).2,p⟩,_,n⟩,_,e,n⟩
  rintro ⟨y,_,l,g,_,n⟩
  obtain ⟨_,j,s,w,u,x,p,⟨z,a,b⟩,_,e⟩ := (c y).mp l
  have q := shiftClosed.recover o d r s k w v u t p n e
  obtain ⟨rfl,rfl⟩ := q
  rwa [map_at m a]

theorem goodMarkedSet.sees (h : goodMarkedSet V κ B X J)
    (o : V.Ordinal κ) (l : V.mem i J) (r : V.mem j J)
    (u : V.mem i j) (d : V.mem β i) :
    seesBit V X B i β ↔ seesBit V X B j β := by
  have p : relativeTicket V (fun U s => ∃ f, V.mem f U ∧ shiftGraph V (s 1) (s 2) (s 0) f) := by
    apply relativeTicket.some
    apply shiftGraph.ticket
  obtain ⟨φ,t⟩ := p.neg
  have tr := sharp_marked_stage_transitive o h.level
  have ord := sharp_marked_stage_ordinals o h.level.choose_spec.1 _ h.level.choose_spec.2
  have x := (ord _ (ord_mem o (h.ordinals _ l))).mpr (h.ordinals _ l)
  have y := (ord _ (ord_mem o (h.ordinals _ r))).mpr (h.ordinals _ r)
  have b := tr _ x _ d
  have side (j) (s : V.mem j X) :
      (∀ z, V.mem z X → V.mem z B → sharpClassSat V.mem (fun x => V.mem x X)
        (push z (push j (fun _ => β))) φ) ↔ ¬seesBit V X B j β := by
    have w (z) (e : V.mem z X) := t X tr (push z (push j (fun _ => β)))
      (by rintro (_|_|k); exact e; exact s; exact b)
    exact ⟨fun k ⟨z,e,a,p⟩ => (w _ e).mp (k _ e a) p,fun k z e a =>
      (w _ e).mpr (fun p => k ⟨z,e,a,p⟩)⟩
  exact not_iff_not.mp ((side _ x).symm.trans ((h.test_pair o l r u d φ).trans (side _ y)))

end IU13B2.Dyadic.InternalTree.Loom
