import IU4102RestrictedHidden
import IU4102PreparedExtraAlphabet

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z j : N M}

open IU4101MarkerOwnership IU4101TwoSortStage IU4101OrderedNumericWords IU4101CanonicalRawPoint

theorem within_code (H d : M.obj) (u : N M) {w : Γ → N M} (dw : Num A w) :
    D A (fun γ => Within s H d u (w γ)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt dw.up.lo).imp ((symbol_at_code s.P s.B s.C s.E (V.const d)
    (Num.const u) (dw.up.look j)).mem (V.const H))

theorem within_physical (on : Within s H d z (initialWord s.P a))
    (markers : ∀ j, j < lo (triples a) →
      M.mem (symbolAt s.P s.B s.C s.E d z (entryMarker s.P a j)) H)
    (rows : ∀ j, j < lo (triples a) → Within s H d z (hi (hi (oldTriple a j)))) :
    Within s H d z (physicalWord s.P a) := by
  let R := fun j => j ≤ lo (triples a) → Within s H d z (wordPrefix s.P a j)
  have dc : D (base M) (fun x => R (asN M x)) := by
    let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp (within_code s _ _ _
      (word_prefix_code s.P (Num.const a) j))
  apply D.ind (r:=R) dc _ _ _ (.inl rfl)
  · intro _
    rw [word_prefix_zero]
    exact on
  intro j ih lt
  have hj := Sle.mp lt
  rw [word_prefix_succ]
  apply within_append s _ (rows _ hj)
  intro y hy
  rw [snoc_len] at hy
  rcases ltS.mp hy with last|early
  · rw [last,snoc_read_last]
    exact markers j hj
  rw [snoc_read_old _ _ early]
  exact ih (.inr hj) _ early

theorem within_extra (eq : WordMatch s (shared (bookOf s h) d t k) d t
      (rankIndex s.P k) (rankIndex s.P i) a b) :
    Within s (extraAlphabet s h d t k i) d (rankIndex s.P i) a :=
  fun j hj => (extra_letter s h d t k i _).mpr ⟨_,eq.2 j hj⟩

theorem extra_marker (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (inH : M.mem (symbolAt s.P s.B s.C s.E d (rankIndex s.P k) a)
      (shared (bookOf s h) d t k)) :
    M.mem (markAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i) a)
      (extraAlphabet s h d t k i) := by
  have ka := s.trees.height.1 _ ia _ (IU4103.succMem pr)
  obtain ⟨ke,ku⟩ := rank_index_actual (P:=s.P) ka
  obtain ⟨ie,iz⟩ := rank_index_actual (P:=s.P) ia
  have adj : IU4102.succ (rank s.P.I (rankIndex s.P k)) (rank s.P.I (rankIndex s.P i)) :=
    by rwa [ke,ie]
  obtain ⟨l,eq⟩ := (alphabet_members _ _ _ _ _ _ _).mp (shared_right _ _ _ _ _ inH)
  exact (extra_letter s h d t k i _).mpr ⟨markName s.P _ _ l,
    (marker_agreement s ku iz adj (y:=a) (y':=l) rfl rfl inH).mpr eq⟩

theorem restricted_over_extra (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (one : ¬ Private (bookOf s h) d t k)
    (eq : Restricted s (shared (bookOf s h) d t k) d t k i m n) :
    Over s (extraAlphabet s h d t k i) d i (hi (term (bookOf s h) d i m)) := by
  let a := full s d i m
  let u := rankIndex s.P k
  let H := shared (bookOf s h) d t k
  have keys (j : N M) (_ : j < lo (triples a)) : KeptBy s H d u a j := by
    have yes : M.mem (symbolAt s.P s.B s.C s.E d u (lo (oldTriple a j)))
        (alphabet (bookOf s h) d k) := (alphabet_members _ _ _ _ _ _ _).mpr ⟨_,rfl⟩
    exact (shared_iff _ _ _ _ _).mpr ⟨yes,Classical.byContradiction fun h' => one ⟨_,yes,h'⟩⟩
  have all := kept_all s H d u a keys
  have fields := (restriction_iff_fields s h ia pr (shared_left _ _ _ _) (shared_right _ _ _ _)).mp eq
  have nz : ¬ IU4102.void i := fun z => z _ (IU4103.succMem pr)
  have nl : ¬ IU4102.lim i := fun l => l.2 ⟨_,pr⟩
  simp only [term,bookOf,lowerView,ite_eq_right nz,ite_eq_right nl,hi_cp]
  apply within_physical s (a:=a)
  · rw [initialWord]
    split
    · exact within_extra s h fields.mainWord
    next ne => exact within_append s (within_extra s h (fields.parent ne).2) (within_extra s h fields.mainWord)
  · intro j hj
    unfold entryMarker a
    rw [(full_ranks s ia pr d m).1,(full_ranks s ia pr d m).2]
    exact extra_marker s h ia pr (keys _ hj)
  intro j hj
  have row := (fields.rows j (all.1.symm ▸ hj)).2.2
  have key : look (keptAt s (shared (bookOf s h) d t k) d (rankIndex s.P k)
      (full s d i m)) j = j := all.2 j hj
  rw [key] at row
  exact within_extra s h row

#print axioms within_physical
#print axioms extra_marker
#print axioms restricted_over_extra
end IU4102PreparedSplit
