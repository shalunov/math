import IU4102SaturateLink

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
variable {s : Setting M} {T R S' f g h : M.obj} {a b p q : N M}
variable {w' v' : N M}
variable (F : Layout s)

open IU4101ContinuationDenseLean

def TaggedRanks (s : Setting M) (w : N M) :=
  ∀ p q, Meets w p q → SameRank p q ∧ active s.P (lo p)

theorem taggedRanksCode (s : Setting M) {w : Γ → N M} (dw : Num A w) :
    D A (fun x => TaggedRanks s (w x)) := by
  apply D.allN
  apply D.allN
  let p := (Num.norm (V.last A)).up
  let q := Num.norm (V.last A.up)
  exact (meets_code dw.up.up p q).imp ((p.lo.eq q.lo).and (active_code s.P p.lo))

def Layout.Processed (v w' n : N M) :=
  ∀ i, i < n → (∃ q, F.Counterpart q (hi (look v i))) →
    ∃ q, TargetUsed w' q ∧ F.Counterpart q (hi (look v i))

theorem Layout.processedCode (v : N M) {w' n : Γ → N M} (du : Num A w') (dn : Num A n) :
    D A (fun x => F.Processed v (w' x) (n x)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  let t := ((Num.const v).look i).hi
  let q := Num.norm (V.last A.up)
  apply D.imp (i.lt dn.up)
  apply D.imp
  · apply D.exN
    exact F.counterCode q t.up
  apply D.exN
  exact (target_used_code du.up.up q).and (F.counterCode q t.up)

theorem Layout.supply (act : Action s U) (sv : Shape s v) (tv : TargetUsed v t)
    (tags : TaggedRanks s w') (old : Holds s U w') (origin : F.Origin w v w') :
    ∃ u, Pre w' u ∧ TaggedRanks s u ∧ Holds s U u ∧ F.Origin w v u ∧
      ((∃ q, F.Counterpart q t) → ∃ q, TargetUsed u q ∧ F.Counterpart q t) := by
  have stop : Pre w' w' := ⟨IU823FO.refl _,fun _ _ => rfl⟩
  by_cases done : ∃ q, TargetUsed w' q ∧ F.Counterpart q t
  · exact ⟨w',stop,tags,old,origin,fun _ => done⟩
  by_cases ex : ∃ q, F.Counterpart q t
  · obtain ⟨q,link⟩ := ex
    have atQ : active s.P (lo q) := by
      obtain ⟨p,hp⟩ := tv
      rw [link.1]
      exact targetRead sv hp
    obtain ⟨x,mv⟩ := act.ontoAt (active_mem atQ) (hi q).ok
    let m : N M := ⟨x,(act.types mv).2.1⟩
    let u := appendPair w' (cp (lo q) m) q
    have hu : Holds s U u := by
      have hu := appendHolds (m:=m) (b:=hi q) old mv
      rwa [IU4101DenseMixed.pair_split q] at hu
    refine ⟨u,append_pre _ _ _,?_,hu,?_,fun _ =>
      ⟨q,⟨_,(meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩,link⟩⟩
    · intro p l hp
      rcases (meets_append _ _ _ _ _).mp hp with h|⟨rfl,rfl⟩
      · exact tags _ _ h
      exact ⟨lo_cp _ _,by rwa [lo_cp]⟩
    rintro l ⟨p,hp⟩
    rcases (meets_append _ _ _ _ _).mp hp with h|⟨_,rfl⟩
    · exact origin l ⟨_,h⟩
    exact .inr ⟨t,tv,link⟩
  exact ⟨w',stop,tags,old,origin,fun h => (ex h).elim⟩

/-- Sweep the internally finite list exactly once. The intermediate
words need only preserve ranks and the prescribed action. -/
theorem Layout.sweep (act : Action s U) (sh : Shape s w) (sv : Shape s v)
    (old : Holds s U w) :
    ∃ w', Pre w w' ∧ TaggedRanks s w' ∧ Holds s U w' ∧ F.Origin w v w' ∧ F.Serves w' v := by
  let P (n : N M) := n ≤ lo v → ∃ u, Pre w u ∧ TaggedRanks s u ∧ Holds s U u ∧
    F.Origin w v u ∧ F.Processed v u n
  have code : D (base M) (fun t => P (asN M t)) := by
    let n := Num.norm (V.root M)
    apply D.imp (n.le (Num.const (lo v)))
    apply D.exN
    let u := Num.norm (V.last (base M))
    exact (D.pre (Num.const w) u).and ((taggedRanksCode s u).and
      ((completes_code (V.const _) (V.const _) (V.const U) u).and
        ((F.originCode w v u).and (F.processedCode v u n.up))))
  have init : P 0 := fun _ =>
    ⟨w,⟨IU823FO.refl _,fun _ _ => rfl⟩,
      fun _ _ h => ⟨sh.1.2.1 _ _ h,sh.2.2 _ _ h⟩,old,fun _ h => .inl h,
      fun j hj => (lt0 j hj).elim⟩
  have step (n : N M) (ih : P n) : P (S n) := by
    intro le
    have nv := tll (next n) le
    obtain ⟨w',pre,tags,hold,origin,done⟩ := ih (le_of_lt nv)
    have tv : TargetUsed v (hi (look v n)) :=
      ⟨lo (look v n),n,nv,(IU4101DenseMixed.pair_split _).symm⟩
    obtain ⟨u,p,a,b,c,d⟩ := F.supply act sv tv tags hold origin
    refine ⟨u,structural_prefix_trans pre p,a,b,c,?_⟩
    intro j hj ex
    rcases ltS.mp hj with rfl|jn
    · exact d ex
    obtain ⟨q,hit,link⟩ := done j jn ex
    exact ⟨q,use_mono p hit,link⟩
  obtain ⟨u,p,a,b,c,d⟩ := D.ind (r:=P) code init step (lo v) (IU823FO.refl _)
  refine ⟨u,p,a,b,c,?_⟩
  rintro t ⟨q,j,jv,eq⟩
  have sol := d j jv
  rwa [eq,hi_cp] at sol

#print axioms Layout.processedCode
#print axioms Layout.supply
#print axioms Layout.sweep
end IU4102Physical
