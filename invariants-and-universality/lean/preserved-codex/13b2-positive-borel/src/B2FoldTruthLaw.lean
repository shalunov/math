import B2FoldTruthHull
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


theorem foldLaw.rank (h : Inaccessible V η) (v : levels V η H) :
    foldLaw V (V.app H η) V.omega := by
  intro k a o D d Z z j _ Q _ r
  have t := widthGuard.up h v o a r.1
  obtain ⟨Y,i,π,u,m,e,l,b,c,f,w,p,s,y⟩ := r.hull o ⟨t.1,.inr t.2.1⟩
  obtain ⟨g,n,q⟩ := V.onto_of_small y ⟨_,w⟩
  have ym := rank_mem_of_small_transitive_onto h v (rank_member_small h v a) n q u
  refine ⟨Y,ym,i,rank_map_mem h v d ym m,π,rank_map_mem h v ym z b.1,
    g,rank_map_mem h v a ym n,u,m,foldCount.iff.mpr e,foldCount.iff.mpr l,
    foldTruth.rank h v ym z b,c,f,w,p,s,n,?_⟩
  intro x m₀
  obtain ⟨a,j,rfl⟩ := q _ m₀
  exact ⟨a,j,(n.2 _ j).2⟩

theorem foldLaw.image (h : Inaccessible V η) (v : levels V η H)
    (e : Elementary V (V.app H η) X i) (t : V.isTrans X) : foldLaw V X V.omega := by
  have f := innerEmbedding.ofFull e (v.trans h.1.1 (at_top _ _)) t
  have w := rank_omega_mem h v
  have z : foldLaw V X (V.app i V.omega) :=
    (f.read (foldLaw.ticket V) (V.env V.omega) (fun _ => w)).mp (foldLaw.rank h v)
  rwa [(actual_selected_omega_fixed e f.tx t w).1] at z

end IU13B2.Dyadic.InternalTree.Loom
