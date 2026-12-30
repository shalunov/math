import B2FullMarkBits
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


/-- A literal missing subset at the very next level. The diagonal is
    computed on all one-entry seeds, even if the target is not closed
    under arbitrary maps on their domain. -/
theorem localMove.ceiling (r : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V η U) (h : Inaccessible V η) (e : A = V.app U η)
    (k : V.mem κ η) (l : Inaccessible V ℓ) :
    ∃ y, V.sub y (V.app W ℓ) ∧ ¬V.mem y r.T := by
  have u := r.issuer
  obtain ⟨L,w⟩ := u.v.restrict u.h.1.1 u.ellδ
  have eq := u.v.agree w u.h.1.1 (below_top u.ellδ) (at_top _ _)
  have cl : seedClosed V κ A := e.symm ▸ seedClosed.rank h v k
  have words := (r.issue.literalSpan r.before r.after r.step.1 cl).2.2.2
  have ih := seedCardinality w l words
  obtain ⟨D,d,limit,single⟩ := oneSeedStock u.v u.h u.ellδ
  have low := tuplesLow w l u.kell (K:=r.K) (fun z => (r.edge.tuples z).mp)
  have p := r.edge.sourcePairs
  have bound := rank_power_mem l w (column_product l w low low p)
  obtain ⟨g,gm,gin,onto⟩ := inaccessible_rank_enumeration l w
  obtain ⟨b₀,bm,inj,_⟩ := V.inverse gm gin onto
  have tr := w.trans l.1.1 (at_top _ _)
  have kc : V.AtMost (V.power r.Z) ℓ := V.trans (sub_bound (tr _ bound)) ⟨b₀,bm,inj⟩
  obtain ⟨P,t⟩ := V.cartesian r.I (V.power r.Z)
  have small := targetProduct l (V.refl_bound _) t ih kc
  have tx := u.r.trans u.θo (at_top _ _)
  have pp := issuer_below u _ (u.v.mono u.h.1.1 (at_top _ _) u.ellδ _ (eq.symm ▸ bound))
  have z := tr _ (rank_omega_mem l w) _ V.laws.infinity.1.1
  have one := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  have lists := (innerGround.rank l w).lists
  have dt : V.sub D (V.app L ℓ) :=
    fun _ m => lists.tuple one (fixedMapUp (w.ordinals l.1.1 (at_top _ _)) ((d _).mp m))
  obtain ⟨y,m,no⟩ := targetBits dt z (fun _ b => (single _ b).1) t
    (V.trans small limit) u.el.1 (tx _ pp)
  rw [eq]
  refine ⟨y,?_,?_⟩
  · intro a b
    obtain ⟨x,c,rfl⟩ := m.1 _ b
    exact rank_limit_closed_ordered w l.1.1 (inaccessible_no_last_rank l) (dt _ c) (m.2 _ c).1
  intro b
  obtain ⟨s,C,si,c,bits⟩ := r.bitTest v h e k b
  exact no _ _ si c (fun _ q => bits _ ((r.edge.labels _).mpr (single _ q).2))

end IU13B2.Dyadic.InternalTree.Loom
