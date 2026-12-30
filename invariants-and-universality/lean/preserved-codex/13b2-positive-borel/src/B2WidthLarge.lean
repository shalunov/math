import B2WidthBase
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


variable {s₁ : returnData V}

theorem returnData.formed.second (r : s₁.formed Q A X k ℓ T i W p)
    (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (y : Inaccessible V σ) (w : levels V σ H') (x : X = V.app H' σ)
    (m : V.mem k η) (s' : V.mem ℓ σ)
    (i₀ : Inaccessible V δ) (v₀ : levels V δ W') (z : V.mem X (V.app W' δ)) :
    ∃ D R α r₀ U q j, rankedRoster V X s₁.I s₁.K s₁.E s₁.F D R α r₀ U q ∧
      V.mem D (V.app W' δ) ∧ V.mem R (V.app W' δ) ∧ V.mem α (V.app W' δ) ∧ V.mem r₀ (V.app W' δ) ∧
      V.mem U (V.app W' δ) ∧ V.mem q (V.app W' δ) ∧ V.mem j (V.app W' δ) ∧
      fiberConstants V X U s₁.K q j ∧ s₁.edge X A k ℓ U j D q := by
  subst A X
  obtain ⟨_,_,_,s,_,inc⟩ := r
  unfold returnData.base at s
  have d := s.quotient
  have o := s.owner y w s'
  have t := w.trans y.1.1 (at_top _ _) _ inc
  have b := s.bridge
  obtain ⟨D,R,α,r₀,U,q,l⟩ := d.ranked h v b.small (V.app H' σ)
  have cg := d.congruence h v b.small b.target y w o.unary.input l.reps
  have sub : V.sub s₁.L D := by
    intro z zm
    obtain ⟨f',a,D',C,rfl,n,i',j',k',w',mf⟩ := d.classes.entry zm
    exact (l.reps.2 _ (t _ n) _ i').mpr ⟨_,_,j',k',w',fixedMapUp t mf⟩
  have model : fiberModel V η H σ H' (V.app H η) s₁.B (V.app H' σ) U s₁.f s₁.I
      s₁.K s₁.Z s₁.P s₁.E s₁.F D q ℓ :=
    ⟨h,v,rfl,y,w,rfl,o.labels,fun _ t => by
      obtain ⟨d,u,e⟩ := (o.tuples _).mp t
      exact ⟨_,_,u,e⟩,o.unary.input,b,l.reps,l.trans,l.collapse.2.1.map,l.onto,l.membership cg⟩
  obtain ⟨j,q'⟩ := model.constants
  obtain ⟨dm,rm,am,r₁,um,qm⟩ := l.small i₀ v₀ z (v₀.trans i₀.1.1 (at_top _ _) _ z _ o.unary.output)
  have a₁ := v.ordinals h.1.1 (at_top _ _) _ m
  have d₀ := model.span d sub t s.span q'
  have hi := s.jump
  rw [← model.diagonalAgree d sub t q' a₁] at hi
  exact ⟨_,_,_,_,_,_,_,l,dm,rm,am,r₁,um,qm,rank_map_mem i₀ v₀ z um q'.1,q',
    ⟨o,model.quotient q',model.ambient,model.target,model.elementary q',d₀,
      fun _ r => (model.diagonalAgree d sub t q' (b.source _ a₁ _ r)).trans (s.fixes _ r),hi⟩,
    b.source,b.target,b.arrow,model.image d sub inc s.span q',
    fun _ r => (model.diagonalAgree d sub t q' r).symm,s.fixes,s.jump,s.span,d,sub,
    fun _ r => (model.agree d sub t q' r).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
