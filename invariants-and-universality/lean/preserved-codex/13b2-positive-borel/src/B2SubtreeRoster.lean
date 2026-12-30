import B2SubtreePaths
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


theorem subtreeCopy.trace (c : subtreeCopy V L I J U F P A T f π R)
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
  obtain ⟨nw,zero,l,a,s,t⟩ := path.subCollapse h kw
  have base i x (r : StageArrow V (V.app f J) V.empty k i)
      (v : V.mem x (V.app (V.app f L) V.empty)) :
      V.atPair ρ x (V.app (V.app R k) (V.app i x)) := by
    rw [c.squares z kw p₀ r j₀ x v,c.run.start,← seed_pull_function_read c.rootMap.1 m u b v]
    exact (u.2 _ v).2
  obtain ⟨g,y,r⟩ := actual_attempt_canonical_node h.diag nw zero kw l a s
    (fun _ _ h => (t _).mpr ⟨_,h⟩)
    (fun i w => ⟨_,(e.1.choose_spec.2 _ w).2,(e.2 _ w).2.1⟩)
    e.unique (fun i w => (e.2 _ w).1) (c.elementary kw).2 base
  exact ⟨ρ,g,u,b,y,r⟩

theorem subtreeCopy.roster (c : subtreeCopy V L I J U F P A T f π R)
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
        (c.run.domain.choose_spec.2 _ z).2,node,read⟩
    exact ⟨_,b _ _ z q,q⟩)
  exact ⟨W,⟨B,m⟩,r⟩

theorem subtreeCopy.extendRow (c : subtreeCopy V L I J U F P A T f π R)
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
  rw [map_at (c.run.maps _ kw) u₁] at square
  have read := z.cocycle i k ℓ b g d iw kw lw ik (.inr kl') jb arrow jd x xu
  rw [map_at u₂ bx] at read
  have il : TreeStep V (V.app f I) i ℓ := by
    rcases ik with rfl|t
    · exact .inr kl'
    exact .inr (w.hull.transitive w.order w.tree.trans _ _ _ t kl')
  have dx := ((z.admissible i ℓ d iw lw il jd).1.2 _ xu)
  rw [read] at dx
  exact ⟨(pair_domain (c.run.maps _ kw) u₁).2,(t _ _).mpr
    ⟨⟨_,(ord_mem V.omega_ord mw).1 _ nm _ ln,h⟩,_,dx.2,
      square ▸ ((c.run.maps _ lw).2 _ dx.1).2⟩⟩

theorem chartRoster.subCoherent (r : chartRoster V L I J f E π R W)
    (c : subtreeCopy V L I J U F P A T f π R) (e : chartEnum V (V.app f L) T E)
    (kw : V.mem k V.omega) (lw : V.mem ℓ V.omega)
    (kl : V.atPair I k ℓ) (j₁ : StageArrow V J k ℓ j) :
    chartTransport V j (V.app W k) (V.app W ℓ) := by
  obtain ⟨n,p,g,a,j₀,ρ,Q,b,x,y,l,_,_,_,rb,o,t⟩ := r.2 _ kw
  obtain ⟨m,q,d,a',j',ρ',Q',b',x',y',l',_,_,_,rb',o',t'⟩ := r.2 _ lw
  rw [← map_at c.run.domain.choose_spec rb] at t
  rw [← map_at c.run.domain.choose_spec rb'] at t'
  have s : AttemptShape V (V.app W k) n p g := ⟨_,x,y⟩
  have s' : AttemptShape V (V.app W ℓ) m q d := ⟨_,x',y'⟩
  obtain ⟨nm,pq⟩ := l.subPrefix l' c.placed.tree kl
  have v := (actual_attempt_shape_rows o s).1
  have u := (actual_attempt_shape_rows o' s').1
  have j₂ := (c.placed.tree.diagram.admissible _ _ _ kw lw (.inr kl) j₁).1
  refine ⟨_,_,_,_,_,_,s,s',nm,pq,?_⟩
  intro i σ z
  obtain ⟨k',h⟩ := (v i).mpr ⟨_,z⟩
  obtain ⟨τ,w⟩ := (u i).mp ⟨_,pq _ h⟩
  have ik := ((l.subCollapse c.placed kw).2.2.2.2.2 _).mpr ⟨_,h⟩
  refine ⟨τ,w,?_⟩
  intro a b p₀
  obtain ⟨bk,m₁⟩ := c.extendRow e kw lw kl j₁ ik nm l'.1 (t _ _ z) (t' _ _ w) p₀
  exact ⟨_,(j₂.2 _ bk).2,m₁⟩

theorem chartRoster.subShift (r : chartRoster V L I J f E π R W)
    (c : subtreeCopy V L I J U F P A T f π R) (e : chartEnum V (V.app f L) T E)
    (kw : V.mem k V.omega) (lw : V.mem ℓ V.omega)
    (kl : V.atPair I k ℓ) (j₁ : StageArrow V J k ℓ j)
    (wx : V.mem V.omega (V.app L k)) (tx : V.mem T (V.app L k))
    (rx : V.mem ρ (V.app L k)) (m : V.Map ρ V.omega T) (u : V.Onto ρ V.omega T)
    (sx : V.mem (V.app W k) (V.app L k)) :
    ActualAttemptExtends V (V.app W ℓ) (V.app j (V.app W k)) := by
  have o := c.placed.tree.diagram
  have a := o.ranks _ kw
  have b := o.ranks _ lw
  have h := o.admissible _ _ _ kw lw (.inr kl) j₁
  obtain ⟨d,z⟩ := chartCountableFixed h a b wx tx rx m u c.placed.hull.c.transitive
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,x,_⟩ := r.2 _ kw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,_⟩ := r.2 _ lw
  exact (r.subCoherent c e kw lw kl j₁).shift e x y h a b wx tx d z sx

theorem subtreeCopy.enumerateCollapse (c : subtreeCopy V L I J U F P A T f π R) :
    ∃ ρ, V.Map ρ V.omega T ∧ V.Onto ρ V.omega T :=
  V.onto_of_small c.placed.hull.c.count
    ⟨_,(c.placed.hull.c.maps.1.2 _ c.placed.hull.c.hull.nat).1⟩

theorem subtreeCopy.everyStage (c : subtreeCopy V L I J U F P A T f π R)
    (base : chartBase V (V.app L V.empty))
    (m : V.Map ρ V.omega T) (u : V.Onto ρ V.omega T)
    (kw : V.mem k V.omega) :
    chartLists V (V.app L k) ∧ V.mem T (V.app L k) ∧ V.mem ρ (V.app L k) := by
  have d := c.placed.tree
  have z := V.laws.infinity.1.1
  obtain ⟨j,v⟩ := d.diagram.arrow _ _ z kw (d.root _ kw)
  have e := d.diagram.admissible _ _ _ z kw (d.root _ kw) v
  have a := d.diagram.ranks _ z
  have b := d.diagram.ranks _ kw
  have h := c.placed.hull.c
  obtain ⟨s,t⟩ := base.small.contains h.transitive h.count
  have r := base.small.map (V.refl_bound _) (a _ base.omega) m s
  obtain ⟨i,w⟩ := chartCountableFixed e a b base.omega t r m u h.transitive
  have fix := actual_selected_omega_fixed e a b base.omega
  have q := elementary_literal_map_image e a b base.omega t r m
  rw [i,fix.1] at q
  have eq : V.app j ρ = ρ := by
    refine V.map_ext q m ?_
    intro n nw
    have y := e.atPair a b r (m.2 _ nw).2
    rw [fix.2 _ nw,w _ (m.2 _ nw).1] at y
    exact map_at q y
  exact ⟨base.lists a b e,i ▸ (e.1.2 _ t).1,eq ▸ (e.1.2 _ r).1⟩

theorem chartRoster.subMembers (r : chartRoster V L I J f E π R W)
    (c : subtreeCopy V L I J U F P A T f π R) (e : chartEnum V (V.app f L) T E)
    (base : chartBase V (V.app L V.empty)) (kw : V.mem k V.omega) :
    V.mem (V.app W k) (V.app L k) := by
  obtain ⟨ρ,m,u⟩ := c.enumerateCollapse
  obtain ⟨h,t,_⟩ := c.everyStage base m u kw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,x,_,o,_⟩ := r.2 _ kw
  rw [← map_at c.placed.tree.levels x] at o
  exact h.attempt e (h.trans _ t) o

theorem chartRoster.subAllArrows (r : chartRoster V L I J f E π R W)
    (c : subtreeCopy V L I J U F P A T f π R) (e : chartEnum V (V.app f L) T E)
    (base : chartBase V (V.app L V.empty))
    (kw : V.mem k V.omega) (lw : V.mem ℓ V.omega)
    (kl : V.atPair I k ℓ) (j₁ : StageArrow V J k ℓ j) :
    ActualAttemptExtends V (V.app W ℓ) (V.app j (V.app W k)) := by
  obtain ⟨ρ,m,u⟩ := c.enumerateCollapse
  obtain ⟨h,t,b⟩ := c.everyStage base m u kw
  exact r.subShift c e kw lw kl j₁ h.omega t b m u (r.subMembers c e base kw)

theorem subtreeCopy.request (c : subtreeCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E) : ∃ q : copyRequest V, chartRequest q L I J f E π := by
  obtain ⟨D,Z,x,y,t⟩ := c.attempts e
  have h := c.placed
  have u := h.hull.naturals h.stages h.values h.tree.levels
  have w : copyGameDiagram V (V.app f I) E (V.app f J) (V.app f L) π (V.app L V.empty) D Z :=
    ⟨fun _ m => (x _).mp m,fun _ _ a b => (y _ _).trans
      ⟨fun l => l.2.2,fun l => ⟨a,b,l⟩⟩,⟨_,u.1⟩,e.total,e.unique,
      ⟨T,fun i z => (e.2 i z).1⟩,c.rootMap.1⟩
  let q : copyRequest V := ⟨_,_,_,_,_,_,_,_,w,⟨_,h.diag⟩,h.hull.forward h.order h.tree.forward⟩
  have p : properDiagram q :=
    ⟨h.hull.transitive h.order h.tree.trans,e.index,c.rootMap⟩
  exact ⟨q,rfl,rfl,rfl,rfl,rfl,rfl,p,x,t⟩

theorem subtree.prescribed (d : subtree V L I J U F)
    (base : chartBase V (V.app L V.empty)) (params : List V.obj) :
    ∃ P A T f π R E W, (∀ x ∈ params, V.mem x A) ∧
      subtreeCopy V L I J U F P A T f π R ∧ chartEnum V (V.app f L) T E ∧
      chartRoster V L I J f E π R W ∧
      (∀ k, V.mem k V.omega → V.mem (V.app W k) (V.app L k)) ∧
      (∀ k l j, V.mem k V.omega → V.mem l V.omega → V.atPair I k l → StageArrow V J k l j →
        ActualAttemptExtends V (V.app W l) (V.app j (V.app W k))) ∧
      ∃ q : copyRequest V, chartRequest q L I J f E π := by
  obtain ⟨P,A,T,f,π,R,c,m⟩ := d.copy params
  obtain ⟨E,e⟩ := c.enumerations ⟨_,base.omega⟩
  obtain ⟨W,w⟩ := c.roster e
  exact ⟨P,A,T,f,π,R,E,W,m,c,e,w,fun _ kw => w.subMembers c e base kw,
    fun _ _ _ kw lw kl a => w.subAllArrows c e base kw lw kl a,c.request e⟩


end IU13B2.Dyadic.InternalTree.Loom
