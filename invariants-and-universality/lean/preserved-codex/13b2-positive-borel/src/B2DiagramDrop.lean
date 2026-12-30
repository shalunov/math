import B2DiagramAcross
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


theorem fixedOver.frameSequence {J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : frameCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (m : fixedMeasure V (V.app L' V.empty) D Z θ μ)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x)
    : ∃ α, fixedDrop V L' I J' U' α ∧
      ∀ k b, V.mem k V.omega → StageArrow V J' V.empty k b →
        V.app α k = V.app (V.app b μ) (V.app W k) := by
  have a k kw := d.outer.arrow _ k V.laws.infinity.1.1 kw (c.placed.tree.root k kw)
  obtain ⟨B,t⟩ := V.relate V.omega (V.sUnion U')
    (push J' (push μ (push W (V.env V.empty))))
    (fun s => fixedRead V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold fixedRead StageArrow; sets16410)
  change V.Rel V.omega (V.sUnion U') B (fixedRead V J' μ W V.empty) at t
  obtain ⟨α,g,f⟩ := select t (by
    intro k kw
    obtain ⟨b,v⟩ := a _ kw
    have u := d.frameAtNode r c l q m tree kw v
    exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(d.levels.2 _ kw).1,u.2.2.1⟩,
      (d.frameRead r c l q m tree kw v _).mpr rfl⟩)
  have eq k b (kw : V.mem k V.omega) (v : StageArrow V J' V.empty k b) :=
    (d.frameRead r c l q m tree kw v _).mp (f _ kw)
  refine ⟨α,⟨g,?_,?_⟩,eq⟩
  · intro k kw
    obtain ⟨b,v⟩ := a _ kw
    rw [eq _ _ kw v]
    exact (d.frameAtNode r c l q m tree kw v).2.2
  intro k i j kw iw h u
  obtain ⟨b,v⟩ := a _ kw
  obtain ⟨b',v'⟩ := a _ iw
  rw [eq _ _ kw v,eq _ _ iw v']
  exact d.frameAcross r c l q m tree kw iw h v v' u

theorem fixedOver.frameGame {J' : V.obj} {req : copyRequest V} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : frameCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L' V.empty = V.app H κ)
    (u : chartRequest req L I J f E π) :
    ((∃ σ, copyGameBranch V req.attempts req.edges σ) ∧
      OriginalGoodAttemptLimit V req.stages req.order req.root req.target) ∨
    ∃ Z θ μ α, fixedMeasure V (V.app L' V.empty) req.attempts Z θ μ ∧
      fixedDrop V L' I J' U' α ∧
      ∀ k b, V.mem k V.omega → StageArrow V J' V.empty k b →
        V.mem (V.app W k) (V.app b req.attempts) ∧
        V.app α k = V.app (V.app b μ) (V.app W k) := by
  by_cases n : ∃ σ, copyGameBranch V req.attempts req.edges σ
  · obtain ⟨σ,m,b⟩ := n
    have a := req.valid
    exact .inl ⟨⟨σ,m,b⟩,actual_attempt_branch_elementary_limit req.original.choose_spec
      req.forward a.nodes a.order m b a.stages.choose_spec a.enums a.unique a.region.choose_spec⟩
  obtain ⟨θ,g,o,m,t⟩ := ranked_attempt_tree (M:=V) (R:=req.attempts) (μ:=req.edges) n
  obtain ⟨i,_,j,_,_,y,_,tree,_⟩ := u
  rw [i,j,y] at tree
  obtain ⟨D,Z,tn,te,_⟩ := c.attempts l
  have eq := V.laws.ext D req.attempts (fun z => (tn z).trans (tree z).symm)
  subst D
  have w := c.placed.hull.c
  have b := (q.small.contains w.transitive w.count).1
  have z := c.placed.tree.diagram.ranks _ V.laws.infinity.1.1
  have a := d.start
  rw [x] at a
  have u' := rank_subset_mem v a (show V.sub req.attempts (V.app L V.empty) from
    fun _ p => q.small.attempt z q.omega w.count b l ((tree _).mp p))
  obtain ⟨Z',θ',μ,s⟩ := fixedTreeRank h v u' te o m (by
    intro p q' p₁ q₁ pq
    exact t _ _ p₁ q₁ ((req.valid.order _ _ p₁ q₁).mpr ((te _ _).mp pq).2.2))
  rw [← x] at s
  obtain ⟨α,p,e⟩ := d.frameSequence r c l q s tree
  exact .inr ⟨_,_,_,_,s,p,fun _ _ k b' => ⟨(d.frameAtNode r c l q s tree k b').1,e _ _ k b'⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
