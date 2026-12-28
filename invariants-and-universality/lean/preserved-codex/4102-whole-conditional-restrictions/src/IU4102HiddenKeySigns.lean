import IU4102HiddenKeyMember
import IU4102Task
import IU4102NewClassFresh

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
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}

open IU4101RecordKeyFilter IU4101DualSuccessorPlacement
variable {H : M.obj} {low up downBits upBits : N M}

theorem old_source_le {a b : N M} (hit : Meets w a b) : hi a ≤ w := by
  obtain ⟨u,_,e⟩ := hit
  have same : hi (lo (look w u)) = hi a := by rw [e,lo_cp]
  rw [←same]
  exact ll (hi_le_self _) (ll (lo_le_self _) (look_le_self _ _))

theorem old_target_le {a b : N M} (hit : Meets w a b) : hi b ≤ w := by
  obtain ⟨u,_,e⟩ := hit
  have same : hi (hi (look w u)) = hi b := by rw [e,hi_cp]
  rw [←same]
  exact ll (hi_le_self _) (ll (hi_le_self _) (look_le_self _ _))

theorem source_avoids (big : w < n) (r : N M) : ¬ SourceUsed w (cp r n) := by
  rintro ⟨_,h⟩
  exact nlt (by simpa only [hi_cp] using old_source_le h) big

theorem marked_le (mk : Mark s w i n) : n ≤ w := by
  obtain ⟨_,h⟩ := mk
  simpa only [hi_cp] using old_target_le h

structure SourceSigns (s : Setting M) (w : N M) (i : M.obj) (P test : N M → Prop)
    (L B : N M) : Prop where
  includeAt : ∀ m, m < lo L → M.mem i s.P.a ∧ P (look L m)
  distinct : ∀ m n, m < lo L → n < lo L → m ≠ n → look L m ≠ look L n
  hit : ∀ a b, Meets w a b → rank s.P.I (lo a) = i → P (hi a) →
    ∃ t, t < lo L ∧ look L t = hi a ∧ (IU823FO.bool (look B t) = 1 ↔ test (hi b))

theorem source_signs (sh : Shape s w) (i : M.obj) {P test : N M → Prop}
    (dp : TestCode P) (dt : TestCode test) :
    ∃ L B, SourceSigns s w i P test L B := by
  let r := rankIndex s.P i
  let pick' := fun n => M.mem i s.P.a ∧ hasSlot w r n ∧ P n
  have code : TestCode pick' := fun j =>
    ((V.const i).mem (V.const s.P.a)).and (((has_slot_code w r) j).and (dp j))
  let L := positions pick' (S w)
  let f := fun t : N M =>
    if ∃ b, Meets w (cp r (look L t)) b ∧ test (hi b) then (1 : N M) else 0
  have inside : Inside f := by
    apply graph_exists
    apply Num.cond _ (Num.const 1) (Num.const 0)
    apply D.exN
    let b := Num.norm (V.last (base M))
    exact (meets_code (Num.const w) ((Num.const r).cp
      ((Num.const L).look (Num.norm (V.root M)).up)) b).and (dt b.hi)
  refine ⟨L,tab (lo L) f,?_,?_,?_⟩
  · intro j hj
    have on := ((member_positions code (S w) _).mp ⟨_,hj,rfl⟩).2
    exact ⟨on.1,on.2.2⟩
  · exact fun _ _ h1 h2 ne eq => ne (Hidden.position_inj code (S w) h1 h2 eq)
  intro a b hit ri yes
  have active' := sh.2.2 _ _ hit
  have er : r = lo a := by unfold r; rw [← ri,rank_index_read active']
  have slot : cp r (hi a) = a := by rw [er,IU4101DenseMixed.pair_split]
  have kept : pick' (hi a) :=
    ⟨ri ▸ active_mem active',⟨b,slot.symm ▸ hit⟩,yes⟩
  obtain ⟨t,ht,eq⟩ := (member_positions code (S w) _).mpr ⟨ltS.mpr (old_source_le hit),kept⟩
  change look L t = hi a at eq
  have ok : (∃ b', Meets w a b' ∧ test (hi b')) ↔ test (hi b) :=
    ⟨fun ⟨_,h,g⟩ => ((sh.1.1 _ _ _ _ h hit).mp rfl) ▸ g,fun g => ⟨_,hit,g⟩⟩
  refine ⟨_,ht,eq,?_⟩
  rw [look_tab inside ht]
  by_cases q : test (hi b)
  · simp [f,eq,slot,ok,q,IU823FO.bool,nz]
  simp [f,eq,slot,ok,q,IU823FO.bool,nz.symm]

theorem raw_answer (s : Setting M) (h : Batch M) (act : Actual s h D₀)
    (ia : M.mem i s.P.a) (ki : IU4102.succ k i) (d : M.obj) (n m : N M) :
    RawTest (prepared (bookOf s h) d) i n.v m.v (0 : N M).v ↔ answer s h d k i n m = 1 :=
  IU4101CanonicalObservations.canonical_edge act.raw h.table s.trees s.zero s.allocation
    (s.trees.height.1 _ ia _ (IU4103.succMem ki)) ia ki m n

theorem all_code : TestCode (fun _ : N M => True) :=
  fun j => (j.eq j).congr (fun _ => iff_true_intro rfl)

theorem lower_code (s : Setting M) (h : Batch M) (d H k : M.obj) :
    TestCode (fun m => Over s H d k (hi (term (bookOf s h) d k m))) :=
  fun j => over_code s H d k (prepared_term_code s h d k j).hi

#print axioms source_signs
#print axioms raw_answer
end IU4102Physical
