import B2UpperRowsSpan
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


theorem lowCopy.liftRows (p₀ : lowCopy V A B f k ℓ I K Z P E F L q)
    (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (s : ampleCarrier V δ H' X) (l : V.mem ℓ δ) (y : V.mem η δ) (u : V.mem k A) :
    ∃ T i W p, subtreeCarrier V X T i k ℓ I K Z P E F W p ∧
      returnCut V A k ℓ i I K E F W p B f L q := by
  subst A
  have b := s.owner p₀ l
  have c := p₀.bridge
  have d := p₀.quotient
  have m : V.mem (V.app H η) X := by
    rw [← s.base.agree v s.large.1.1 (below_top y) (at_top _ _)]
    exact s.contains _ (column_level s.base y)
  have sm := s.restrict h v y
  have r := sm.stocks _ c.small
  have t := sm.contains
  obtain ⟨D,R,α,r₀,T,p,z⟩ := d.ranked h v c.small X
  have cg := sm.trace c.small d c.target z.reps
  have inc : V.sub L D := by
    intro y y₀
    obtain ⟨g,a,D',C,rfl,n,i,j,k',w',mf⟩ := d.classes.entry y₀
    exact (z.reps.2 _ (t _ n) _ i).mpr ⟨_,_,j,k',w',fixedMapUp t mf⟩
  have mod₀ : rowQuotient V η H (V.app H η) B X T f I K Z P E F D p ℓ :=
    ⟨h,v,rfl,r,b.labels,fun x t => by
      obtain ⟨a,u,e⟩ := (b.tuples _).mp t
      exact ⟨_,_,u,e⟩,c,z.reps,z.trans,z.collapse.2.1.map,z.onto,z.membership cg⟩
  obtain ⟨i,j⟩ := mod₀.constants
  have s' := mod₀.span d inc t p₀.span j
  have eq := mod₀.image d inc m p₀.span j
  have r₁ := mod₀.diagonalAgree d inc t j (x := k) u
  have hi := p₀.jump
  rw [← r₁] at hi
  exact ⟨T,i,D,p,⟨b,mod₀.quotient j,r.tr,mod₀.target,mod₀.elementary j,s',
    fun _ r => (mod₀.diagonalAgree d inc t j (c.source _ u _ r)).trans (p₀.fixes _ r),hi⟩,
    c.source,c.target,c.arrow,eq,fun _ r => (mod₀.diagonalAgree d inc t j r).symm,p₀.fixes,
    p₀.jump,p₀.span,d,inc,fun _ r => (mod₀.agree d inc t j r).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
