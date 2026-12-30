import B2SubtreeCarrier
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


variable {g₀ : V.obj} {a₂ : localMove V δ W H κ ℓ θ R Y j Q}

theorem innerGround.rank (h : Inaccessible V η) (v : levels V η W) :
    innerGround V (V.app W η) := by
  have a := chartBase.rank h v
  exact ⟨⟨v.trans h.1.1 (at_top _ _),a.omega,a.insert,a.ranges⟩,innerSelect.rank h v,
    fixedPairs.rank h v,fixedSelect.rank h v,fixedGenerators.rank h v,fixedWords.rank h v,
    fixedFields.rank h v,innerTables.rank h v,innerRules.rank v⟩

/-- Use only the larger rank for the comparison of the full graphs.
    The owner, labels, critical point and both literal tables are read
    by the original small first move. -/
structure subtreeCarried
    (r : localMove V δ W H κ ℓ θ R Y j A)
    (s : localMove V δ W H' κ' ℓ' θ R' Y' j' A)
    (X : V.obj) (t : localMove V δ W H κ ℓ θ R Y j X) : Prop where
  earlier : fixedSlice t r
  source : V.mem s.T X
  carrier : subtreeCarrier V r.T (V.app t.f s.T) (V.app t.f s.f)
    (V.app r.f κ') (V.app r.f ℓ') (V.app r.f s.I) (V.app r.f s.K)
    (V.app r.f s.Z) (V.app r.f s.V₀) (V.app r.f s.E₁) (V.app r.f s.E₂)
    (V.app t.f s.W₀) (V.app t.f s.q)
  square : ∀ x, V.mem x A →
    V.app (V.app t.f s.f) (V.app r.f x) = V.app t.f (V.app s.f x)

variable {a₃ : localMove V δ W H' κ' ℓ' θ R' Y' j' A}
variable {a₄ : localMove V δ W H' κ' ℓ' θ R' Y' j' B}
variable {a₅ : localMove V δ W H κ ℓ θ R Y j X}

theorem fixedSlice.carryTwo (h : fixedSlice a₅ a₁) (p : fixedSlice a₄ a₃)
    (small : Inaccessible V η) (v : levels V η L) (x : A = V.app L η) (y : V.mem ℓ' η)
    (inside : innerGround V B)
    (big : Inaccessible V ν) (w : levels V ν U) (eq : X = V.app U ν)
    (bx : V.mem B X) (tx : V.mem a₄.T X) : subtreeCarried a₁ a₃ X a₅ := by
  have ax := h.inside
  have z : V.mem a₃.T X := p.target.symm ▸ a₅.before _ tx _ (a₄.step.1.2 _ p.inside).1
  have l := a₃.subtreeLow small v x y
  have q := l.realize v small x
  have rt {D Z F : V.obj} (d : V.mem D X) (z : V.mem Z X) (m : V.Map F D Z) :
      V.mem F X := by
    rw [eq] at d z ⊢
    exact rank_map_mem big w d z m
  have f := rt ax z a₃.step.1
  have b := rt bx tx a₄.step.1
  have e := innerEmbedding.ofFull a₅.step a₅.before a₅.after
  refine ⟨h,z,?_,fun x u => by rw [h.acts _ u]; exact e.entry ax z f a₃.step.1 u⟩
  have d := q.small w big (eq ▸ ax) l.labels (eq ▸ z)
  rw [← eq] at d
  have move : Elementary V (V.app a₅.f A) (V.app a₅.f a₃.T) (V.app a₅.f a₃.f) := by
    have m := a₃.step.1
    rw [p.target] at m ⊢
    exact subtreeImage a₅.step a₅.before a₅.after bx tx b a₄.step inside a₄.after p.inside f m p.acts
  have top := q.carry a₅.step a₅.before a₅.after ax z f l.labels l.tuples l.unary l.binary d.1 d.2
  have seed : seedClosed V κ' A := x.symm ▸ seedClosed.rank small v (small.1.1.1 _ y _ a₃.issuer.kell)
  have sp := subtreeRead.shift a₅.step a₅.before a₅.after ax z f (a₅.before _ ax _ l.labels)
    a₃.step.1 (a₃.issue.literalSpan a₃.before a₃.after a₃.step.1 seed).2.2.1
  have ty := a₅.step.map_trans a₅.after z a₃.after
  have jump := a₃.jumps l.crit
  have bound : V.sub (V.app a₁.f ℓ') (V.app (V.app a₅.f a₃.f) (V.app a₁.f κ')) := by
    rw [h.acts _ l.crit,h.acts _ l.width,e.entry ax z f a₃.step.1 l.crit]
    exact (e.read (relativeTicket.sub V 0 1) (push ℓ' (V.env (V.app a₃.f κ')))
      (by rintro (_|n); exact a₅.before _ ax _ l.width; exact a₅.before _ z _ (a₃.step.1.2 _ l.crit).1)).mp jump.2.1
  rw [← h.target,← h.acts _ l.labels,← h.acts _ l.tuples,← h.acts _ l.unary,
    ← h.acts _ l.binary] at top
  rw [← h.target,← h.acts _ l.labels] at sp
  rw [← h.target] at move
  refine ⟨l.transfer a₁.step a₁.after v small x,top,a₁.after,ty,move,sp,?_,bound⟩
  have test : relativeTicket V (fun _ s => ∀ t, V.mem t (s 0) → V.atPair (s 1) t t) := by
    apply relativeTicket.inside
    apply relativeTicket.atPair
  have g : ∀ t, V.mem t (V.app a₅.f κ') → V.atPair (V.app a₅.f a₃.f) t t :=
    (e.read test (push κ' (V.env a₃.f))
      (by rintro (_|n); exact a₅.before _ ax _ l.crit; exact f)).mp (by
        intro t r
        have z := (a₃.step.1.2 _ (a₃.before _ l.crit _ r)).2
        rwa [jump.1 _ r] at z)
  rw [h.acts _ l.crit]
  exact fun _ m => map_at move.1 (g _ m)

end IU13B2.Dyadic.InternalTree.Loom
