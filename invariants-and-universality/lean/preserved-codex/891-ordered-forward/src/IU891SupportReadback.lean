import IU891Suppliers

/-! Comparing computation on the actual shortened sections and on
the original outcome. No assertion about existence of support is used. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

variable {F G g : M.obj}

theorem supplier_readback (lk : k < W.n)
    (e : Factors W.w W.n (observed W F G) (S k) g) (s : M.obj) :
    Supplies M W.full (priorAndBlock W.w W.n k) s F G ↔
      Big M (wordLaw W.w k) (fun p => Big M (law W.w k) (fun x =>
        below M (read M x s) (read M (sectionAt W.w k g p) x))) := by
  let P := fun p => below M (read M (read M p k.v) s) (read M g p)
  have d : D (base M) P := belowD (((V.root M).rd (V.const _)).rd (V.const _))
    ((V.const g).rd (V.root M))
  have l := Sle.mpr lk
  have u := wordUltra W.valid
  have v := valid_le W.valid l
  apply Iff.trans (b:=Big M (wordLaw W.w (S k)) P)
  · rw [keep_event u (wordUltra v) (prefix_map W.valid l) d]
    have same (p) (hp : M.mem p (tuples W.w W.n))
        (a : read M (observed W F G) p = read M g (trunc (S k) p)) :
        below M (read M (second M (read M (priorAndBlock W.w W.n k) p)) s)
          (read M G (read M F p)) ↔ P (read M (prefixGraph W.w W.n (S k)) p) := by
      rw [observed_read (W:=W) hp] at a
      unfold P
      rw [prior_read ((mem_tuples _ _ _).mp hp),snd_pair,prefixGraph,
        rd_graph (truncV (Num.const _) (V.root M)) hp,trunc_read _ (next k),a]
    exact ⟨fun h => u.combine e h (fun p hp a => (same p hp a).mp),
      fun h => u.combine e h (fun p hp a => (same p hp a).mpr)⟩
  rw [one_more v d]
  apply big_congr (wordUltra (valid_le W.valid (le_of_lt lk)))
  intro p _
  apply big_congr (W.valid _ lk).2
  intro x hx
  unfold P
  rw [section_read hx,snoc_last]

def ComputesRow (W T : Word M) (F : M.obj) (j : N M) (t s : M.obj) :=
  let k := randIndex W T F j t
  Big M (wordLaw W.w k) (fun p => Fair M (fun z =>
    let x := vector M (W.rows k) (read M W.params k.v) z
    below M (read M x s) (read M (randSection W T F j t p) x)))

theorem computes_iff (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) (tag : M.mem (randIndex W T F j t).v W.tags) (s : M.obj) :
    Supplies M W.full (priorAndBlock W.w W.n (randIndex W T F j t)) s F (position T.w T.n j t) ↔
      ComputesRow W T F j t s := by
  have e := (random_bound r h).2.2
  apply Iff.trans (supplier_readback (W:=W) (F:=F) (G:=position T.w T.n j t)
    e.1 e.2.2.1 s)
  apply big_congr (wordUltra (valid_le W.valid (le_of_lt e.1)))
  intro p _
  exact coins_event W.valid e.1 (W.random _ e.1 tag)
    (belowD ((V.root M).rd (V.const s)) ((V.const (randSection W T F j t p)).rd (V.root M)))

theorem active_iff_computed (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) (tag : M.mem (randIndex W T F j t).v W.tags) :
    let k := randIndex W T F j t
    M.mem (M.ordered j.v t) (participants W T F k) ↔
      ∃ s, M.mem s (W.rows k) ∧ ComputesRow W T F j t s := by
  apply Iff.trans (participant_iff F (random_bound r h).2.2.1 tag h)
  exact exists_congr fun s => and_congr_right fun _ => computes_iff r h tag s

theorem no_row_witness (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) (tag : M.mem (randIndex W T F j t).v W.tags)
    (miss : ¬ M.mem (M.ordered j.v t) (participants W T F (randIndex W T F j t))) :
    let k := randIndex W T F j t
    (∀ B, M.sub B (degrees M) →
      (Fair M (fun z => M.mem (degree (join (T.par j t) z)) B) ↔
        Big M (wordLaw W.w k) (fun p => Fair M (fun z =>
          M.mem (read M (randSection W T F j t p)
            (vector M (W.rows k) (read M W.params k.v) z)) B)))) ∧
    Big M (wordLaw W.w k) (fun p =>
      Maps M (vectors M (W.rows k)) (degrees M) (randSection W T F j t p) ∧
      ∀ d, Fair M (fun z => read M (randSection W T F j t p)
        (vector M (W.rows k) (read M W.params k.v) z) ≠ d)) ∧
    ∀ s, M.mem s (W.rows k) → ¬ ComputesRow W T F j t s := by
  have e := (random_bound r h).2.2
  exact ⟨random_prefix_fresh r h tag,random_sections W.valid e (W.random _ e.1 tag),
    fun s hs a => miss ((active_iff_computed r h tag).mpr ⟨s,hs,a⟩)⟩

end IU891.Ordered
