import IU891Conditioning

/-! Exact internal prefixGraph, coordinate and pair projections. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


variable {w : Table M} {I a J b K F : M.obj}

structure RandomAt (w : Table M) (i : N M) (I a : M.obj) : Prop where
  parameters : lists M I a
  nonempty : ∃ t, M.mem t I
  domain : space w i = vectors M I
  measure : law w i = coins M I a

structure CategoryAt (w : Table M) (i : N M) : Prop where
  domain : space w i = IU882.Q M
  measure : IU882.CategoryQ M (law w i)

/-- Block labels and parameter tables are sets in M. The tag set
contains exactly the random indices, with alternation at successors. -/
structure Word (M : Model.{u}) where
  w : Table M
  n : N M
  tags : M.obj
  indices : M.obj
  params : M.obj
  valid : Valid w n
  tagged : M.sub tags n.v
  random : ∀ i, i < n → M.mem i.v tags →
    RandomAt w i (read M indices i.v) (read M params i.v)
  category : ∀ i, i < n → ¬ M.mem i.v tags → CategoryAt w i
  alternating : ∀ i, S i < n → (M.mem (S i).v tags ↔ ¬ M.mem i.v tags)

theorem read_event (v : Valid w n) {P : M.obj → Prop}
    (d : D (base M) P) :
    Big M (wordLaw w n) P ↔
      Holds w n (IU881.cut M (tuples w n) P) 0 M.empty :=
  event v (zle n) (empty_at w) fun q hq =>
    (mem_cut _ d q).trans (and_iff_right ((mem_tuples w _ _).mpr hq))

theorem pull_event (v : Valid w n) (F B : M.obj) :
    M.mem (pull M (tuples w n) F B) (wordLaw w n) ↔
      Big M (wordLaw w n) (fun q => M.mem (read M F q) B) := by
  rw [← (wordUltra v).big_iff (pull_sub _ _ _)]
  exact big_congr (wordUltra v) (fun _ hx => (mem_pull _ _ _ _).trans (and_iff_right hx))

def prefixGraph (w : Table M) (n k : N M) := graphOn M (tuples w n) (trunc k)

theorem prefix_map (v : Valid w n) (l : k ≤ n) :
    Realizes M (tuples w n) (wordLaw w n) (tuples w k) (wordLaw w k) (prefixGraph w n k) := by
  have d := truncV (Num.const k) (V.root M)
  refine ⟨oldUltra (wordUltra v),oldUltra (wordUltra (valid_le v l)),
    maps_graph d (fun _ h => (mem_tuples w _ _).mpr
      (truncate w ((mem_tuples w _ _).mp h) l)),fun B s => ?_⟩
  rw [wordLaw,wordLaw,mem_suffix,mem_suffix,and_iff_right s,and_iff_right (pull_sub _ _ _)]
  symm
  apply prefix_read v l _ (zle k) (empty_at w)
  intro q hq
  have h := (mem_tuples w _ _).mpr hq
  rw [mem_pull,and_iff_right h,prefixGraph,rd_graph d h]

def coord (w : Table M) (n i : N M) := graphOn M (tuples w n) (fun q => read M q i.v)

theorem coord_map (v : Valid w n) (l : i < n) :
    Realizes M (tuples w n) (wordLaw w n) (space w i) (law w i) (coord w n i) := by
  have d := (V.root M).rd (V.const i.v)
  refine ⟨oldUltra (wordUltra v),oldUltra (v i l).2,
    maps_graph d (fun _ h => ((mem_tuples w _ _).mp h).2 _ l),fun B s => ?_⟩
  rw [wordLaw,mem_suffix,and_iff_right (pull_sub _ _ _),← (v i l).2.big_iff s]
  symm
  apply single_at v l (d.mem (V.const B))
  intro q hq
  have h := (mem_tuples w _ _).mpr hq
  rw [mem_pull,and_iff_right h,coord,rd_graph d h]

theorem coins_event (v : Valid w n) (h : i < n) (r : RandomAt w i I a)
    {P : M.obj → Prop} (d : D (base M) P) :
    Big M (law w i) P ↔ Fair M (fun z => P (vector M I a z)) := by
  obtain ⟨L,m⟩ := sep (space w i) d
  have u := (v i h).2
  have s : M.sub L (space w i) := fun _ hx => ((m _).mp hx).1
  rw [big_congr (q:=fun q => M.mem q L) u (fun _ hq => ((m _).trans (and_iff_right hq)).symm),
    u.big_iff s,r.measure,mem_coins,and_iff_right (show M.sub L (vectors M I) by rwa [← r.domain])]
  apply fair_congr
  intro z
  rw [m,r.domain,and_iff_right (vector_in _ _ _)]

theorem cat_event (r : CategoryAt w i) {P : M.obj → Prop} (d : D (base M) P) :
    Big M (law w i) P ↔ IU882.Comeager M (fun z => P (IU882.cls z)) := by
  obtain ⟨L,m⟩ := sep (IU882.Q M) d
  have u := r.measure.1
  have s : M.sub L (IU882.Q M) := fun _ hx => ((m _).mp hx).1
  rw [big_congr (q:=fun q => M.mem q L) u (fun _ hq => ((m _).trans (and_iff_right hq)).symm),
    u.big_iff s,r.measure.2 L s]
  have e : (fun z : Real M => M.mem (IU882.cls z) L) = (fun z => P (IU882.cls z)) :=
    funext fun _ => propext ((m _).trans (and_iff_right ((IU882.q_spec _).mpr ⟨_,rfl⟩)))
  rw [e]

def priorAndBlock (w : Table M) (n i : N M) :=
  graphOn M (tuples w n) (fun q => M.ordered (trunc i q) (read M q i.v))

theorem prior_read (h : At w n p) (i : N M) :
    read M (priorAndBlock w n i) p = M.ordered (trunc i p) (read M p i.v) :=
  rd_graph ((truncV (Num.const _) (V.root M)).ord ((V.root M).rd (V.const _)))
    ((mem_tuples w _ _).mpr h)

theorem source_projection (v : Valid w n) (l : i < n) (r : RandomAt w i I a) :
    SourceMarginal M (tuples w n) (wordLaw w n) (priorAndBlock w n i)
      (tuples w i) (wordLaw w i) I a := by
  have le := le_of_lt l
  refine ⟨r.parameters,oldUltra (wordUltra (valid_le v le)),
    maps_graph ((truncV (Num.const i) (V.root M)).ord ((V.root M).rd (V.const _))) ?_,?_⟩
  · intro q hq
    have z := (mem_tuples w _ _).mp hq
    exact in_cross ((mem_tuples w _ _).mpr (truncate w z le)) (r.domain ▸ z.2 i l)
  intro B _
  rw [pull_event v,disintegrate v le (((V.const _).rd (V.root _)).mem (V.const _))]
  apply big_congr (wordUltra (valid_le v le))
  intro q hq
  have z := (mem_tuples w _ _).mp hq
  let P := fun x => M.mem (M.ordered q x) B
  have d : D (base M) P := ((V.const q).ord (V.root _)).mem (V.const B)
  apply Iff.trans _ (coins_event v l r d)
  have u := suffix_ultra v le z
  have j := suffix_fixed v le z
  apply Iff.trans (b:=Big M (suffix w n i q) (fun t => P (read M t i.v)))
  · constructor
    · intro g
      apply u.combine j g
      intro t ht f e
      rwa [prior_read ((mem_tuples w _ _).mp ht),f] at e
    · intro g
      apply u.combine j g
      intro t ht f e
      rw [prior_read ((mem_tuples w _ _).mp ht),f]
      exact e
  have dl : D (base M) (fun t => P (read M t i.v)) :=
    ((V.const q).ord ((V.root M).rd (V.const _))).mem (V.const _)
  obtain ⟨L,m⟩ := sep (tuples w n) dl
  have e (t) (ht : At w n t) : M.mem t L ↔ P (read M t i.v) :=
    (m t).trans (and_iff_right ((mem_tuples w _ _).mpr ht))
  rw [event v le z e,step w v l z]
  apply big_congr (v i l).2
  intro x hx
  have t := skip (B:=L) v (refl n) dl (fun y hy => (finish w n L y).trans (e _ hy))
    (i:=S i) (by
      intro a ha _ c _ b _
      rw [snoc_read _ _ (Sle.mp ha)]) (Sle.mpr l) (extend w z (v i l).1 hx)
  rwa [snoc_last] at t

def twoBlocks (w : Table M) (n i j : N M) :=
  graphOn M (tuples w n) (fun q => M.ordered (read M q i.v) (read M q j.v))

theorem pair_read (h : At w n p) (i j : N M) :
    read M (twoBlocks w n i j) p = M.ordered (read M p i.v) (read M p j.v) :=
  rd_graph (((V.root M).rd (V.const _)).ord ((V.root M).rd (V.const _)))
    ((mem_tuples w _ _).mpr h)

theorem target_projection (v : Valid w n) (l : i < j) (h : j < n)
    (r : RandomAt w i I a) (c : CategoryAt w j) :
    TargetMarginal M (tuples w n) (wordLaw w n) (twoBlocks w n i j) I a := by
  refine ⟨r.parameters,maps_graph (((V.root M).rd (V.const _)).ord
    ((V.root M).rd (V.const _))) ?_,?_⟩
  · intro q hq
    have z := (mem_tuples w _ _).mp hq
    exact in_cross (r.domain ▸ z.2 i (trans l h)) (c.domain ▸ z.2 j h)
  intro B _
  rw [wordLaw,mem_suffix,and_iff_right (pull_sub _ _ _)]
  apply Iff.trans (pair_at v l h (P:=fun x y => M.mem (M.ordered x y) B)
    (fun d e => (d.ord e).mem (V.const _)) (by
      intro q hq
      rw [mem_pull,and_iff_right ((mem_tuples w _ _).mpr hq),pair_read hq]))
  rw [coins_event v (trans l h) r (IU882.dBig _ (((V.root M).up.ord (V.last _)).mem (V.const _)))]
  exact fair_congr (fun z => cat_event c (((V.const _).ord (V.root M)).mem (V.const _)))

end IU891.Ordered
