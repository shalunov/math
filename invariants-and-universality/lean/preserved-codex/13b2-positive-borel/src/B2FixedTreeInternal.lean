import B2FixedTreeFields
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

theorem fixedLeftBound (w : V.atPair f x y) :
    V.mem x (V.sUnion (V.sUnion f)) := by
  apply (V.laws.union_spec _ _).mpr
  refine ⟨V.pair x y,(V.laws.union_spec _ _).mpr ⟨_,w,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem fixedFields.rank (h : Inaccessible V η) (v : levels V η H) (b : Bool) :
    fixedFields V (V.app H η) b := by
  constructor
  · intro f w
    obtain ⟨D,p⟩ := V.cut (V.sUnion (V.sUnion f)) (V.env f)
      (fun s => ∃ y, V.atPair (s 1) (s 0) y) (by sets16410)
    change ∀ x, V.mem x D ↔ V.mem x (V.sUnion (V.sUnion f)) ∧ ∃ y, V.atPair f x y at p
    exact ⟨D,rank_subset_mem v (rank_union_mem h v (rank_union_mem h v w))
      (fun _ z => ((p _).mp z).1),fun _ z => ((p _).mp z).2,
      fun x y l => (p _).mpr ⟨fixedLeftBound l,y,l⟩⟩
  intro f u g w
  obtain ⟨P,t⟩ := V.cartesian (V.sUnion (V.sUnion f)) (V.sUnion (V.sUnion g))
  have q := column_product h v (rank_union_mem h v (rank_union_mem h v u))
    (rank_union_mem h v (rank_union_mem h v w)) t
  obtain ⟨D,p⟩ := V.cut P (push f (V.env g))
    (fun s => ∃ i k x y, V.atPair (s 1) i x ∧ V.atPair (s 2) k y ∧
      s 0 = V.ordered i k ∧ testAt V b x y)
    (by cases b <;> simp only [testAt, Bool.false_eq_true, ite_false, ite_true] <;> sets16410)
  change ∀ z, V.mem z D ↔ V.mem z P ∧ ∃ i k x y, V.atPair f i x ∧ V.atPair g k y ∧
    z = V.ordered i k ∧ testAt V b x y at p
  refine ⟨D,rank_subset_mem v q (fun _ z => ((p _).mp z).1),fixedTest.iff.mpr ?_⟩
  intro z
  rw [p]
  refine ⟨And.right,fun a => ⟨?_,a⟩⟩
  obtain ⟨i,k,x,y,o,r,rfl,_⟩ := a
  exact (product_entry t _ _).mpr ⟨fixedLeftBound o,fixedLeftBound r⟩

theorem fixedFields.domain {b : Bool} (p : fixedFields V A b)
    (u : V.mem f A) (g : V.Map f D X) : V.mem D A := by
  obtain ⟨C,q,l,r⟩ := p.1 _ u
  suffices C = D from this ▸ q
  apply V.laws.ext
  intro x
  constructor
  · intro m
    obtain ⟨y,t⟩ := l x m
    exact (pair_domain g t).1
  exact fun m => r _ _ (g.2 _ m).2

theorem fixedFields.test {b : Bool} (p : fixedFields V A b)
    (u : V.mem f A) (w : V.mem j A) (m : ShortBinaryTest V f j D b) : V.mem D A := by
  obtain ⟨S,r,t⟩ := p.2 _ u _ w
  have eq := V.laws.ext S D (fun z => (fixedTest.iff.mp t z).trans (m z).symm)
  exact eq ▸ r

end IU13B2.Dyadic.InternalTree.Loom
