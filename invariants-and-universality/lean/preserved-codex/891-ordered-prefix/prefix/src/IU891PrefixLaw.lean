import IU891Forward

/-! The shortest map still has the exact output law. This provides
the original graph, rather than just a reducibility statement. -/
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


variable {w : Table M} {W T : Word M} {F G Y L f g t : M.obj}

theorem factor_event (v : Valid w n) (l : k ≤ n) (a : Factors w n f k g) (B : M.obj) :
    Big M (wordLaw w n) (fun p => M.mem (read M f p) B) ↔
    Big M (wordLaw w k) (fun p => M.mem (read M g p) B) := by
  rw [keep_event (wordUltra v) (wordUltra (valid_le v l)) (prefix_map v l)
    (((V.const g).rd (V.root M)).mem (V.const B))]
  have u := wordUltra v
  constructor
  · intro z
    apply u.combine a z
    intro q hq e b
    rw [prefixGraph,rd_graph (truncV (Num.const k) (V.root M)) hq,← e]
    exact b
  · intro z
    apply u.combine a z
    intro q hq e b
    rw [prefixGraph,rd_graph (truncV (Num.const k) (V.root M)) hq,← e] at b
    exact b

theorem canonical_law (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (m : Realizes M T.outcomes T.full Y L G) (u : Ultra M Y L)
    (a : EndsAt W.w W.n Y (observed W F G) y k) :
    Realizes M (tuples W.w (S k)) (wordLaw W.w (S k)) Y L
      (canonical W.w W.n Y (observed W F G) y (S k)) := by
  have v := valid_le W.valid (Sle.mpr a.1)
  refine ⟨oldUltra (wordUltra v),m.target,a.2.1,fun B h => ?_⟩
  rw [pull_event v,← factor_event W.valid (Sle.mpr a.1) a.2.2.1,
    ← u.big_iff h,keep_event (wordUltra T.valid) u m ((V.root M).mem (V.const B)),
    keep_event (wordUltra W.valid) (wordUltra T.valid) r
      (((V.const G).rd (V.root M)).mem (V.const B))]
  apply big_congr (wordUltra W.valid)
  intro p hp
  rw [observed_read (W:=W) hp]

theorem canonical_sections (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (m : Realizes M T.outcomes T.full Y L G) (u : Ultra M Y L)
    (a : EndsAt W.w W.n Y (observed W F G) y k) (h : M.sub B Y) :
    M.mem B L ↔ Big M (wordLaw W.w k) (fun p => Big M (law W.w k)
      (fun x => M.mem (read M (finalSection W.w W.n Y (observed W F G) y k p) x) B)) := by
  have v := valid_le W.valid (Sle.mpr a.1)
  rw [(canonical_law r m u a).push B h,pull_event v,
    one_more v (((V.const _).rd (V.root M)).mem (V.const _))]
  apply big_congr (wordUltra (valid_le W.valid (le_of_lt a.1)))
  intro p _
  apply big_congr (W.valid k a.1).2
  intro x hx
  rw [finalSection,section_read hx]

def randSection (W T : Word M) (F : M.obj) (j : N M) (t p : M.obj) :=
  finalSection W.w W.n (degrees M) (randOutput W T F j t)
    (degree (T.par j t)) (randIndex W T F j t) p

theorem randSectionV (W T : Word M) (F : M.obj) (j : N M) (t : M.obj) {a : Γ → M.obj}
    (d : V A a) : V A (fun z => randSection W T F j t (a z)) :=
  sectionV _ _ _ d

/-- Exact prefixes and the actual fair-coordinate law for a random
output whose last source factor is random. -/
theorem random_prefix_law (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) (tag : M.mem (randIndex W T F j t).v W.tags)
    (B : M.obj) (s : M.sub B (degrees M)) :
    let k := randIndex W T F j t
    Fair M (fun z => M.mem (degree (join (T.par j t) (row M z (asN M t)))) B) ↔
      Big M (wordLaw W.w k) (fun p => Fair M (fun z =>
        M.mem (read M (randSection W T F j t p)
          (vector M (W.rows k) (read M W.params k.v) z)) B)) := by
  have a := (random_bound r h).2.2
  have c := T.random _ h.1 h.2.1
  have b := W.random _ a.1 tag
  apply Iff.trans (represented_row T.valid h.1 c h.2.2 s).symm
  apply Iff.trans (canonical_sections r (position_law T.valid h.1 c h.2.2)
    (row_ultra T.valid h.1 c h.2.2) a s)
  exact big_congr (wordUltra (valid_le W.valid (le_of_lt a.1))) fun p _ =>
    coins_event W.valid a.1 b (((V.const (randSection W T F j t p)).rd (V.root M)).mem (V.const B))

/-- Same graph on the other branch. The order is the original prefix
outside the category quantifier, not a product-space reinterpretation. -/
theorem category_prefix_law (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) (tag : ¬ M.mem (randIndex W T F j t).v W.tags)
    (B : M.obj) (s : M.sub B (degrees M)) :
    let k := randIndex W T F j t
    Fair M (fun z => M.mem (degree (join (T.par j t) (row M z (asN M t)))) B) ↔
      Big M (wordLaw W.w k) (fun p => IU882.Comeager M (fun z =>
        M.mem (read M (randSection W T F j t p) (IU882.cls z)) B)) := by
  have a := (random_bound r h).2.2
  have c := T.random _ h.1 h.2.1
  have b := W.category _ a.1 tag
  apply Iff.trans (represented_row T.valid h.1 c h.2.2 s).symm
  apply Iff.trans (canonical_sections r (position_law T.valid h.1 c h.2.2)
    (row_ultra T.valid h.1 c h.2.2) a s)
  exact big_congr (wordUltra (valid_le W.valid (le_of_lt a.1))) fun p _ =>
    cat_event b (((V.const (randSection W T F j t p)).rd (V.root M)).mem (V.const B))

theorem category_output_law (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.cat j) (B : M.obj) (s : M.sub B (IU882.Q M)) :
    let k := catIndex W T F j
    IU882.Comeager M (fun z => M.mem (IU882.cls z) B) ↔
      Big M (wordLaw W.w k) (fun p => Big M (law W.w k) (fun x =>
        M.mem (read M (finalSection W.w W.n (IU882.Q M)
          (catOutput W T F j) (baseClass M) k p) x) B)) := by
  have c := T.category _ h.1 h.2
  have m := coord_map T.valid h.1
  rw [c.domain] at m
  exact (c.measure.2 B s).symm.trans
    (canonical_sections r m c.measure.1 (category_bound r h).2.2 s)

end IU891.Ordered
