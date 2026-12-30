import B2WideSupport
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

structure wideCollapse (V : ZFCModel.{0}) (P A T f k : V.obj) : Prop where
  hull : wideHull V P A k []
  graph : Fragment.Graph V A A T f

theorem wideRealize (l : List Formula) (h₀ : V.InfiniteCard k) (m : V.AtMost S₁ k)
    (params : List V.obj) :
    ∃ X A U f, wideCollapse V X A U f k ∧ Honest V l A ∧ V.sub S₁ A ∧
      ∀ x ∈ params, V.mem x A := by
  let D := dataSet V S₁ params
  obtain ⟨X,p,w⟩ := reflects_pool V (l.flatMap universalParts) D
  obtain ⟨H,B,t,h,y,k'⟩ := wideGenerated h₀ (wideData h₀ m params) (l.map scopedFormula) [X]
  have xx := k' X (by simp)
  obtain ⟨A,a⟩ := V.cut B (V.env X) (fun s => V.mem (s 0) (s 1)) (ZFCModel.D.atom V 0 1)
  change ∀ x, V.mem x A ↔ V.mem x B ∧ V.mem x X at a
  have ab : V.sub A B := fun _ b => ((a _).mp b).1
  have ax : V.sub A X := fun _ b => ((a _).mp b).2
  have sub : V.sub D A := fun _ i => (a _).mpr ⟨y _ i,p _ i⟩
  have z : wideHull V X A k [] := by
    refine ⟨ax,ZFCModel.trans (sub_bound ab) h.size,sub _ ((data_iff _).mpr (.inr (.inl rfl))),
      ?_,?_,?_,fun _ g => (List.not_mem_nil g).elim⟩
    · intro x y i j
      exact (a _).mpr ⟨h.pairs _ _ (ab _ i) (ab _ j),w.2.1 _ _ (ax _ i) (ax _ j)⟩
    · intro x i c y j
      exact (a _).mpr ⟨h.elements _ (ab _ i) c _ j,w.1 _ (ax _ i) _ j⟩
    intro x y i j d
    apply h.ext _ _ (ab _ i) (ab _ j)
    intro u v
    exact ⟨fun e => (d u ((a _).mpr ⟨v,w.1 _ (ax _ i) _ e⟩)).mp e,
      fun e => (d u ((a _).mpr ⟨v,w.1 _ (ax _ j) _ e⟩)).mpr e⟩
  obtain ⟨C,U,f,g⟩ := Fragment.graph V A
  have e := g.total
  subst C
  exact ⟨X,A,U,f,⟨z,g⟩,h.honest t xx w a,
    fun _ i => sub _ ((data_iff _).mpr (.inl i)),
    fun _ i => sub _ ((data_iff _).mpr (.inr (.inr i)))⟩



end IU13B2.Dyadic.InternalTree.Loom
