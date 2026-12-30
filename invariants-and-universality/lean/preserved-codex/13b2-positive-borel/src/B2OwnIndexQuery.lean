import B2OwnIndexGraft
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


structure markQuery (G : SharpEMDecoder V) (φ : Formula) (e k : V.obj) : Prop where
  code : ∀ i, V.mem (sharpProgramCode V e k i) G.C
  leaf : ∀ t j, sharpTagAt V e t (sharpTag V 2) j ↔ t = sharpTag V 4 ∧ j = V.empty
  rest : ∀ i h, (i,h) ∈ sharpFormulaNodes 0 (.all (.imp .bot φ)) → i ≠ 2 →
    ∀ t j, sharpTagAt V e t (sharpTag V i) j ↔ ∃ a b,
      (a,i,b) ∈ sharpFormulaReads i h ∧ t = sharpTag V a ∧ j = sharpTag V b

theorem markQuery.make (G : SharpEMDecoder V) (φ : Formula) : ∃ e k, markQuery G φ e k := by
  obtain ⟨e,k,m,n,a,b,r⟩ := sharp_compile_ordinary_formula G.literal.1 0 (.all (.imp .bot φ))
  obtain ⟨q,h,t⟩ := markGraft G.literal.1 m
  have l (x j) : sharpTagAt V q x (sharpTag V 2) j ↔ x = sharpTag V 4 ∧ j = V.empty := by
    rw [t,r 2 .bot (by simp [sharpFormulaNodes])]
    simp [sharpFormulaReads]
  have rest (x i j) (d : i ≠ sharpTag V 2) : sharpTagAt V q x i j ↔ sharpTagAt V e x i j := by
    simp [t,d]
  have g : sharpCodeGrammar V V.omega (sharpLiteralMasks V) q := by
    constructor
    · intro x i u v w p r
      by_cases d : i = sharpTag V 2
      · subst i
        exact ((l _ _).mp p).2.trans ((l _ _).mp r).2.symm
      exact a.1 _ _ _ _ w ((rest _ _ _ d).mp p) ((rest _ _ _ d).mp r)
    intro i v
    by_cases d : i = sharpTag V 2
    · subst i
      refine ⟨_,sharp_mark_mask V,fun x _ => ?_⟩
      simp [l,Sets.singleton,V.laws.pair_spec]
    obtain ⟨w,c,u⟩ := a.2 _ v
    exact ⟨w,c,fun x y => (exists_congr fun _ => rest _ _ _ d).trans (u x y)⟩
  have rk : sharpParserRanks V (sharpChildrenTags V) q k := by
    intro x i j p r w v
    rcases (t _ _ _).mp v with v|v
    · exact b _ _ _ _ _ w v
    exact (sharp_atomic_tag_not_child V (a := 4) (by decide) (v.1 ▸ w)).elim
  refine ⟨q,k,fun i => (G.literal.2.1 _).mpr
    ⟨_,_,_,h,n,sharp_tag_natural V i,rfl,rk,g⟩,l,?_⟩
  exact fun i z u d x j => (rest _ _ _ (fun p => d (sharp_tag_injective V p))).trans (r _ _ u x j)

end IU13B2.Dyadic.InternalTree.Loom
