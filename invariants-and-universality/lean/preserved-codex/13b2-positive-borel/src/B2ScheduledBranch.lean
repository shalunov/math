import B2ScheduledIssuer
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

variable {E₀ : N₀.obj}

/-- A receiver using a restricted internal stock, without requiring
    steps from arbitrary embeddings outside it. The schedule concerns
    only old issued edges and the one fixed target and root. -/
theorem scheduled_branch
    (orig : OriginalTreeDiagram V L I J F)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (root : Elementary N₀ (ι.j (V.app L V.empty)) Q₀ π₀)
    (start : V.mem V.empty B) (sub : V.sub B V.omega)
    (sched : V.Map D B T) (zero : V.app D V.empty = V.empty)
    (arrows : ∀ i, V.mem i B → ∃ j f r, ∃ a : issuedEdge V (V.app L i) (V.app L j) f,
      scheduledIssuer ι L I J B D i j f r π₀ Q₀ a) :
    ¬ CopyPositionRank N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ ∧
    (∀ E, (∀ i, N₀.mem i N₀.omega → ∃ q, N₀.atPair E i q ∧ N₀.Map q N₀.omega (N₀.app (ι.j L) i)) →
      (∀ i a b, N₀.atPair E i a → N₀.atPair E i b → a = b) →
      (∀ i a, N₀.atPair E i a → N₀.mem i N₀.omega) →
      SameModelCopiedBranch N₀ (ι.j L) (ι.j I) (ι.j J) E π₀ Q₀ (ι.j U)) := by
  have tree := actual_inclusion_original_tree ι orig lm tr
  have t := lifted_trans ι tr
  have ml : N₀.Map (ι.j L) N₀.omega (ι.j U) := ι.natural ▸ lift_map ι lm
  have bound i (iw : N₀.mem i N₀.omega) : N₀.sub (N₀.app (ι.j L) i) (ι.j A) := by
    obtain ⟨u,q,rfl⟩ := actual_inclusion_nat ι iw
    rw [lift_app ι lm q]
    exact old_subset ι (bd _ q)
  have rt : Elementary N₀ (N₀.app (ι.j L) N₀.empty) Q₀ π₀ := by
    rw [← ι.zero,lift_app ι lm V.laws.infinity.1.1]
    exact root
  obtain ⟨P,_,p,_⟩ := actual_elementary_copy_positions (π := π₀) (Q := Q₀) tree ml bound
  obtain ⟨W,u,v⟩ := intervalStock.make ι P Q₀ L sched
  have live : CopyStock N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ W := by
    constructor
    · rw [← ι.zero]
      exact (v _ _ start root.1).mpr ⟨(p _).mpr ⟨_,_,rfl,by rw [ι.zero]; exact actual_copy_start tree rt⟩,
        fun _ e => (V.laws.empty_spec _ (zero ▸ e)).elim⟩
    intro i c ic pos
    obtain ⟨a,ib,rfl⟩ := (ι.members _ _).mp (u _ _ ic)
    have iw := sub _ ib
    have cm := pos.2.2.1.1
    rw [lift_app ι lm iw] at cm
    obtain ⟨j,f,r,g,h⟩ := arrows a ib
    obtain ⟨_,k,ke,cv,sq⟩ := h.next orig tr lm fw sub root.1 ib pos ((v _ _ ib cm).mp ic).2
    have jw := sub _ h.keep
    have x := ke
    rw [← lift_app ι lm jw] at ke
    rw [← lift_app ι lm iw] at sq
    have j₁ := (rank_nat ι).mpr jw
    have e := (ι.graph _ _ _).mpr h.forward
    have f₁ : StageArrow N₀ (ι.j J) (ι.j a) (ι.j j) (ι.j f) := by
      obtain ⟨_,rfl,g₁⟩ := h.arrow
      exact ⟨_,ι.ordered _ _,(ι.graph _ _ _).mpr g₁⟩
    have n := actual_copy_next tree t pos j₁ e f₁ ke sq
    exact ⟨_,_,_,(v _ _ h.keep x.1).mpr ⟨(p _).mpr ⟨_,_,rfl,n⟩,cv⟩,j₁,e,f₁,ke,sq⟩
  have no := actual_copy_stock_excludes_position_rank tree rt t live
  refine ⟨no,?_⟩
  intro E em ef ed
  have fwd i j (q : N₀.atPair (ι.j I) i j) : N₀.mem i j := by
    obtain ⟨a,b,rfl,rfl,y⟩ := actual_inclusion_graph_entry ι q
    exact (ι.mem _ _).mpr (fw _ _ y)
  exact (actual_same_model_copied_branch_iff_unranked tree fwd t ml em ef ed bound rt).mpr no

end IU13B2.Dyadic.InternalTree.Loom
