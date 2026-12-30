import B2SectionGraphBounded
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


def sectionSingle (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ x y z, V.atPair U x y → V.atPair U x z → y = z

theorem sectionSingle.map (p : V.Map U P D) : sectionSingle V U :=
  fun _ _ _ r s => (map_at p r).symm.trans (map_at p s)

theorem branchValue.single (u : sectionSingle V U) (h : sectionSingle V H)
    (z₀ : branchValue V U H a b y) (z₁ : branchValue V U H a b z) : y = z := by
  obtain ⟨r,ar,s,bs,pr,_⟩ := z₀
  obtain ⟨r',ar',s',bs',_,q⟩ := z₁
  obtain rfl := u _ _ _ ar ar'
  exact q _ _ pr (h _ _ _ bs bs')

theorem sectionRows.recover (r : sectionRows V D P Q U H t₀)
    (u : sectionSingle V U) (h : sectionSingle V H)
    (pq : V.Product P Q W)
    (a₁ : V.Rel D P A (fun x a => ∃ y, V.atPair t₀ x y ∧ V.atPair U a y))
    (b₁ : V.Rel D W B (fun x p => ∃ a b, p = V.ordered a b ∧
      ∃ y, V.atPair t₀ x y ∧ branchValue V U H a b y))
    (dx : V.mem x D) : V.atPair t₀ x y ↔ sectionValue V U H A B x y := by
  constructor
  · intro g
    rcases r _ _ g dx with ⟨a,m,n⟩|⟨a,m,b,l,v⟩
    · exact .inl ⟨_,(a₁.2 _ _ dx m).mpr ⟨_,g,n⟩,n⟩
    have z := (product_entry pq _ _).mpr ⟨m,l⟩
    exact .inr ⟨_,(b₁.2 _ _ dx z).mpr ⟨_,_,rfl,_,g,v⟩,_,_,rfl,v⟩
  rintro (⟨a,m,n⟩|⟨_,m,a,b,rfl,v⟩)
  · obtain ⟨_,_,_,am,t⟩ := a₁.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) t
    obtain ⟨_,i,j⟩ := (a₁.2 _ _ dx am).mp m
    rwa [u _ _ _ n j]
  obtain ⟨_,_,_,pm,t⟩ := b₁.1 _ m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) t
  obtain ⟨_,_,q,_,i,j⟩ := (b₁.2 _ _ dx pm).mp m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) q
  rwa [branchValue.single u h v j]

end IU13B2.Dyadic.InternalTree.Loom
