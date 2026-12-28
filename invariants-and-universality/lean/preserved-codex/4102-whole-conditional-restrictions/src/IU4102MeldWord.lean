import IU4102MeldSlots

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
set_option maxHeartbeats 35000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J p f B : M.obj}
variable {n₀ n₁ : N M}

open IU4101ActualAddressDepth IU4101OrderedTemporaryCompletion IU4101ConeSupport
variable {u p₀ p₁ p' q q' m' l' : N M}

theorem meldSlotCode (s : Setting M) (k R T : M.obj) {p t : Γ → N M}
    (dp : Num A p) (dt : Num A t) : D A (fun z => RelatedSlot s k R T (p z) (t z)) := by
  let i := rank_code (V.const s.P.I) dp.lo
  let j := rank_code (V.const s.P.I) dt.lo
  have via : D A (fun z => ∃ x, IU4102.rel R (rank s.P.I (lo (p z))) (hi (p z)).v x ∧
      IU4102.rel T (rank s.P.I (lo (t z))) (hi (t z)).v x) := D.ex ((rel_code' (V.const R) i.up dp.hi.v.up (V.last A)).and
    (rel_code' (V.const T) j.up dt.hi.v.up (V.last A)))
  exact ((dp.lo.eq dt.lo).and ((i.mem (V.const k)).and via)).congr
    fun _ => ⟨fun x => ⟨x.1,x.2.1,x.2.2⟩,fun x => ⟨x.eq,x.below,x.via⟩⟩

def MeldStep (s : Setting M) (k R T : M.obj) (w v n u : N M) :=
  Pre w u ∧ ∀ p q, Meets u p q ↔ Meets w p q ∨
    ∃ i, i < n ∧ RelatedSlot s k R T p (lo (look v i)) ∧ q = hi (look v i)

theorem meldStepCode (s : Setting M) (k R T : M.obj) (w v : N M)
    {n u : Γ → N M} (dn : Num A n) (du : Num A u) :
    D A (fun x => MeldStep s k R T w v (n x) (u x)) := by
  apply D.and (D.pre (Num.const w) du)
  apply D.allN
  apply D.allN
  let p := (Num.norm (V.last A)).up
  let q := Num.norm (V.last A.up)
  apply D.iff (meets_code du.up.up p q)
  apply D.or (meets_code (Num.const w) p q)
  apply D.exN
  let i := Num.norm (V.last A.up.up)
  let j := (Num.const v).look i
  exact (i.lt dn.up.up.up).and ((meldSlotCode s k R T p.up j.lo).and (q.up.eq j.hi))

theorem MeldStep.nextStep (ar : Action s R) (at' : Action s T)
    (state : MeldStep s k R T w v n u) : ∃ t, MeldStep s k R T w v (S n) t := by
  have change (p q : N M) :
      (Meets u p q ∨ (RelatedSlot s k R T p (lo (look v n)) ∧ q = hi (look v n))) ↔
      (Meets w p q ∨ ∃ i, i < S n ∧ RelatedSlot s k R T p (lo (look v i)) ∧
        q = hi (look v i)) := by
    rw [state.2]
    constructor
    · rintro ((old|⟨i,lt,x⟩)|x)
      · exact .inl old
      · exact .inr ⟨i,ltS.mpr (.inr lt),x⟩
      exact .inr ⟨n,next n,x⟩
    rintro (old|⟨i,lt,x⟩)
    · exact .inl (.inl old)
    rcases ltS.mp lt with rfl|less
    · exact .inr x
    exact .inl (.inr ⟨i,less,x⟩)
  by_cases has : ∃ p, RelatedSlot s k R T p (lo (look v n))
  · obtain ⟨a,h⟩ := has
    refine ⟨appendPair u a (hi (look v n)),structural_prefix_trans state.1 (append_pre _ _ _),?_⟩
    intro p q
    rw [meets_append,← change]
    exact or_congr Iff.rfl (and_congr
      ⟨fun eq => eq.symm ▸ h,fun z => z.unique ar at' h⟩ Iff.rfl)
  refine ⟨u,state.1,?_⟩
  intro p q
  rw [← change]
  exact (or_iff_left (fun x => has ⟨p,x.1⟩)).symm

/-- The merge is carried out over the internal length of the second word.
Each row contributes at most one new pair. -/
theorem meldWord (ar : Action s R) (at' : Action s T) (k : M.obj) (w v : N M) :
    ∃ u, Meld s k R T w v u := by
  let P := fun n => ∃ u, MeldStep s k R T w v n u
  have code : D (base M) (fun x => P (asN M x)) :=
    D.exN (meldStepCode s k R T w v (Num.norm (V.root M)).up (Num.norm (V.last (base M))))
  have init : P 0 := ⟨w,reflPre _,fun _ _ =>
    (or_iff_left fun ⟨i,h,_⟩ => lt0 i h).symm⟩
  have step : ∀ n, P n → P (S n) := fun _ ⟨_,e⟩ => MeldStep.nextStep ar at' e
  obtain ⟨u,pre,spec⟩ := D.ind (r:=P) code init step (lo v)
  refine ⟨u,pre,?_⟩
  intro p q
  rw [spec]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,iv,same,rfl⟩
    exact ⟨_,⟨i,iv,(IU4101DenseMixed.pair_split _).symm⟩,same⟩
  rintro ⟨t,⟨i,iv,eq⟩,same⟩
  refine ⟨i,iv,?_⟩
  rw [eq,lo_cp,hi_cp]
  exact ⟨same,rfl⟩

#print axioms meldWord

end IU4102Physical
