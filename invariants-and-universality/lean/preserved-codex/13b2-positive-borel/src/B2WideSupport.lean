import B2WideClosure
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


open Fragment
variable {S₁ C g₀ : V.obj}
variable {l : List Formula}

theorem wideData (h : V.InfiniteCard k) (s' : V.AtMost S₁ k) (a : List V.obj) :
    V.AtMost (dataSet V S₁ a) k := by
  have one x := ZFCModel.trans (Cross.single_count V x) (sub_bound (infinite_sub h))
  induction a with
  | nil => exact Fragment.union_bound h s' (one _)
  | cons a l ih => exact Fragment.union_bound h ih (one _)

structure wideHull (V : ZFCModel.{0}) (H A k : V.obj) (l : List Formula) : Prop where
  inside : V.sub A H
  size : V.AtMost A k
  nat : V.mem V.omega A
  pairs : Fragment.Tuples V A
  elements : Fragment.Full V A
  ext : Fragment.Ext V A
  agreement : Fragment.Elementary V H l A

theorem wideGenerated (h : V.InfiniteCard k) (s' : V.AtMost S₁ k)
    (l : List Formula) (params : List V.obj) :
    ∃ H A, V.isTrans H ∧ wideHull V H A k l ∧ V.sub S₁ A ∧
      ∀ x ∈ params, V.mem x A := by
  obtain ⟨k',χ,H,b,m,_⟩ := universe_above V (dataSet V S₁ params)
  obtain ⟨f,r,w⟩ := (Fragment.tuples b).both ((Fragment.full V H b.transitive).both
    ((Fragment.extensional b).both (Fragment.elementary b l)))
  obtain ⟨A,a,t,c,e⟩ := wideClosure h r (b.transitive _ m) (wideData h s' params)
  obtain ⟨p,q,u,v⟩ := w _ t e
  exact ⟨H,A,b.transitive,⟨t,c,a _ ((data_iff _).mpr (.inr (.inl rfl))),p,q,u,v⟩,
    fun _ i => a _ ((data_iff _).mpr (.inl i)),fun _ i => a _ ((data_iff _).mpr (.inr (.inr i)))⟩

theorem wideHull.honest (h : wideHull V H B k (l.map scopedFormula)) (t : V.isTrans H)
    (kx : V.mem X B) (w : reflectsList V (l.flatMap universalParts) X)
    (a : ∀ x, V.mem x A ↔ V.mem x B ∧ V.mem x X) : Honest V l A := by
  intro φ i s d
  have f (n) := (a _).mp (d n)
  have e := h.agreement _ (List.mem_map.mpr ⟨φ,i,rfl⟩) (push X s) (by
    rintro (_|n); exact kx; exact (f n).1)
  refine (restrict_sat φ 0 (fun n => n+1) (push X s) s a (fun _ => rfl)).symm.trans
    (e.trans ((scoped_sat (t _ (h.inside _ kx)) s φ).trans
      (w.agree φ ?_ s (fun n => (f n).2))))
  exact fun ψ j => List.mem_flatMap.mpr ⟨_,i,j⟩



end IU13B2.Dyadic.InternalTree.Loom
