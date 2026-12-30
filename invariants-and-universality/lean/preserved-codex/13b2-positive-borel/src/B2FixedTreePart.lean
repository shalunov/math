import B2FixedTreeCut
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

theorem fixedLevels.arrow (p : fixedLevels V L I J U F Q L')
    (iw : V.mem i V.omega) (kw : V.mem k V.omega)
    (s : TreeStep V I i k) (r : StageArrow V J i k j) :
    ∃ f, fixedPart V (V.app L' i) j f ∧ Elementary V (V.app L' i) (V.app L' k) f ∧
      ∀ x, V.mem x (V.app L' i) → V.app f x = V.app j x := by
  have d := p.frame.diagram
  have e := d.admissible _ _ _ iw kw s r
  obtain ⟨f,a,h⟩ := fixedRestrict e (d.ranks _ iw) (d.ranks _ kw) (p.inside i iw)
  rw [p.value _ _ _ iw kw s r] at a
  refine ⟨f,?_,a,h⟩
  intro t
  constructor
  · intro v
    obtain ⟨x,u,rfl⟩ := a.1.1 _ v
    exact ⟨x,_,u,(e.1.2 _ (d.ranks _ iw _ (p.inside i iw) _ u)).2,by rw [h _ u]⟩
  rintro ⟨x,y,u,w,rfl⟩
  rw [← map_at e.1 w,← h x u]
  exact (a.1.2 _ u).2

def fixedEdge (V : ZFCModel.{0}) (w I J L' t f : V.obj) :=
  ∃ i k j X, t = V.ordered i k ∧ V.mem i w ∧ V.mem k w ∧ TreeStep V I i k ∧
    StageArrow V J i k j ∧ V.atPair L' i X ∧ fixedPart V X j f

theorem fixedLevels.table (p : fixedLevels V L I J U F Q L') :
    ∃ J', (∀ i k f, StageArrow V J' i k f ↔ V.mem i V.omega ∧ V.mem k V.omega ∧
      TreeStep V I i k ∧ ∃ j, StageArrow V J i k j ∧ fixedPart V (V.app L' i) j f) ∧
      ∀ i k f, StageArrow V J' i k f → V.mem f (V.power (V.sUnion F)) := by
  obtain ⟨B,h⟩ := V.cartesian V.omega V.omega
  obtain ⟨J',a⟩ := V.relate B (V.power (V.sUnion F))
    (push V.omega (push I (push J (V.env L'))))
    (fun s => fixedEdge V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold fixedEdge TreeStep StageArrow fixedPart; sets16410)
  change V.Rel B (V.power (V.sUnion F)) J' (fixedEdge V V.omega I J L') at a
  have b i k f (m : StageArrow V J' i k f) :
      V.mem (V.ordered i k) B ∧ V.mem f (V.power (V.sUnion F)) := by
    obtain ⟨_,rfl,g⟩ := m
    obtain ⟨x,y,u,r,l⟩ := a.1 _ g
    obtain ⟨v,w⟩ := ordered_inj (M := V) l
    exact ⟨v.symm ▸ u,w.symm ▸ r⟩
  refine ⟨J',?_,fun i k f m => (b i k f m).2⟩
  intro i k f
  constructor
  · intro s
    obtain ⟨w,t⟩ := b _ _ _ s
    obtain ⟨_,rfl,m⟩ := s
    obtain ⟨i',k',j,X,l,u,q,g,r,v,p'⟩ := (a.2 _ _ w t).mp m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
    rw [← map_at p.domain v] at p'
    exact ⟨u,q,g,j,r,p'⟩
  rintro ⟨u,q,g,j,r,p'⟩
  have y := p.frame.diagram.bound _ _ _ r
  have l : V.mem f (V.power (V.sUnion F)) :=
    (V.laws.power_spec _ _).mpr (fun _ z => (V.laws.union_spec _ _).mpr ⟨_,y,p'.sub _ z⟩)
  have w := (h _).mpr ⟨i,k,u,q,rfl⟩
  exact ⟨_,rfl,(a.2 _ _ w l).mpr ⟨i,k,j,_,rfl,u,q,g,r,(p.domain.2 _ u).2,p'⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
