import B2DiagramPrefix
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


theorem frameCopy.trace (c : frameCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E) (kw : V.mem k V.omega)
    (path : chartPath V V.omega V.empty I k n p)
    (j₀ : StageArrow V J V.empty k j) :
    ∃ ρ g, V.Map ρ (V.app (V.app f L) V.empty) (V.app L k) ∧ SeedPullFunc V π j ρ ∧
      chartTrace V (V.app f I) (V.app f J) E R k n p ρ (V.app L k) g := by
  have z := V.laws.infinity.1.1
  have h := c.placed
  have p₀ := h.tree.root _ kw
  have m := (h.tree.diagram.admissible _ _ _ z kw p₀ j₀).1
  obtain ⟨ρ,u,b⟩ := actual_seed_pull_function c.rootMap.1 m
  obtain ⟨nw,zero,l,a,s,t⟩ := path.frameCollapse h kw
  have base i x (r : StageArrow V (V.app f J) V.empty k i)
      (v : V.mem x (V.app (V.app f L) V.empty)) :
      V.atPair ρ x (V.app (V.app R k) (V.app i x)) := by
    rw [c.squares z kw p₀ r j₀ x v,c.family.start,← seed_pull_function_read c.rootMap.1 m u b v]
    exact (u.2 _ v).2
  obtain ⟨g,y,r⟩ := actual_attempt_canonical_node h.diag nw zero kw l a s
    (fun _ _ h => (t _).mpr ⟨_,h⟩)
    (fun i w => ⟨_,(e.1.choose_spec.2 _ w).2,(e.2 _ w).2.1⟩)
    e.unique (fun i w => (e.2 _ w).1) (c.elementary kw).2 base
  exact ⟨ρ,g,u,b,y,r⟩

theorem frameCopy.roster (c : frameCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E) : ∃ W, chartRoster V L I J f E π R W := by
  have d := c.placed.tree
  obtain ⟨B,b⟩ := chartRecord.bound (I := I) (J := J) (I' := V.app f I) (J' := V.app f J)
    (π := π) (R := R) e d.levels
  obtain ⟨D,h⟩ := V.relate V.omega B
    (push V.omega (push V.empty (push I (push J (push L (push (V.app f I)
      (push (V.app f J) (push E (push π (V.env R))))))))))
    (fun s => chartRecord V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10)
      (s 11) (s 0) (s 1))
    (by
      unfold chartRecord chartPath TreeStep ActualAttemptNode StageArrow SeedPullFunc
        NodeCanonicalRow AttemptCanonicalRead AttemptPrefixDomain AttemptAtomic LevyGraph
      sets16410)
  change V.Rel V.omega B D
    (chartRecord V V.omega V.empty I J L (V.app f I) (V.app f J) E π R) at h
  obtain ⟨W,m,r⟩ := select h (by
    intro k z
    obtain ⟨n,p,path⟩ := d.ancestors k z
    obtain ⟨j,s⟩ := d.diagram.arrow _ _ V.laws.infinity.1.1 z (d.root _ z)
    obtain ⟨ρ,g,_,pull,node,read⟩ := c.trace e z path s
    have q : chartRecord V V.omega V.empty I J L (V.app f I) (V.app f J) E π R k
        (V.ordered n (V.ordered p g)) :=
      ⟨n,p,g,_,j,ρ,_,_,rfl,rfl,path,s,pull,(d.levels.2 _ z).2,
        (c.family.domain.choose_spec.2 _ z).2,node,read⟩
    exact ⟨_,b _ _ z q,q⟩)
  exact ⟨W,⟨B,m⟩,r⟩

theorem frameCopy.extendRow (c : frameCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E)
    (kw : V.mem k V.omega) (lw : V.mem ℓ V.omega)
    (kl : V.atPair I k ℓ) (j₁ : StageArrow V J k ℓ j)
    (ik : TreeStep V (V.app f I) i k) (nm : V.mem n m) (mw : V.mem m V.omega)
    (u : NodeCanonicalRow V n E (V.app f J) k (V.app R k) i σ)
    (v : NodeCanonicalRow V m E (V.app f J) ℓ (V.app R ℓ) i τ)
    (s : V.atPair σ x y) :
    V.mem y (V.app L k) ∧ V.atPair τ x (V.app j y) := by
  obtain ⟨a,b,ea,jb,r⟩ := u
  obtain ⟨a',d,ea',jd,t⟩ := v
  have eq := e.unique _ _ _ ea ea'
  subst a'
  have w := c.placed
  have z := w.diag
  have iw := e.index _ _ ea
  have kl' := (w.hull.order w.order kw lw).mpr kl
  obtain ⟨g,arrow⟩ := z.arrow _ _ kw lw (.inr kl')
  obtain ⟨⟨l,ln,h⟩,u,bx,u₁⟩ := (r _ _).mp s
  have u₂ := (z.admissible i k b iw kw ik jb).1
  have xu := (pair_domain u₂ bx).1
  have uk := (pair_domain u₂ bx).2
  have square := c.squares kw lw (.inr kl) arrow j₁ u uk
  rw [map_at (c.family.maps _ kw) u₁] at square
  have read := z.cocycle i k ℓ b g d iw kw lw ik (.inr kl') jb arrow jd x xu
  rw [map_at u₂ bx] at read
  have il : TreeStep V (V.app f I) i ℓ := by
    rcases ik with rfl|t
    · exact .inr kl'
    exact .inr (w.hull.transitive w.order w.tree.trans _ _ _ t kl')
  have dx := ((z.admissible i ℓ d iw lw il jd).1.2 _ xu)
  rw [read] at dx
  exact ⟨(pair_domain (c.family.maps _ kw) u₁).2,(t _ _).mpr
    ⟨⟨_,(ord_mem V.omega_ord mw).1 _ nm _ ln,h⟩,_,dx.2,
      square ▸ ((c.family.maps _ lw).2 _ dx.1).2⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
