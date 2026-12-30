import B2OwnedShrink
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


theorem chartLists.mapRange (h : chartLists V X) (m : V.mem f X) (q : V.Map f D X) :
    ∃ C, V.mem C X ∧ V.Map f D C := by
  obtain ⟨C,v,p⟩ := h.ranges _ m
  refine ⟨_,v,q.1,fun i d => ⟨(p _ (q.2 _ d).1).mpr ?_,(q.2 _ d).2⟩⟩
  have a := (sharp_ambient_ordered_mem_fields h.trans (h.trans _ m _ (q.2 _ d).2)).1
  exact ⟨_,a,(graphIn_iff h.trans m a (q.2 _ d).1).mpr (q.2 _ d).2⟩

theorem ownedTable.inDomain (h : ownedTable V X A f K I E) (t : V.atPair E D B) :
    V.mem D X ∧ V.sub D K := by
  obtain ⟨P,m,g⟩ := h.total
  exact (m _).mp (pair_domain g t).1

theorem subtreeRoster.batch (h : subtreeRoster V X I K E L)
    (t : ownedTable V X A f K I E) (c : chartLists V X) (m : V.Map b V.omega L) :
    ownedBatch V X V.omega K b := by
  intro i a
  obtain ⟨g,s,D,B,e,n,_,r,_,l,g'⟩ := h.entry (m.2 _ a).1
  exact ⟨_,(m.2 _ a).2,g,s,e,D,(t.inDomain r).1,l,c.mapRange n g'⟩

end IU13B2.Dyadic.InternalTree.Loom
