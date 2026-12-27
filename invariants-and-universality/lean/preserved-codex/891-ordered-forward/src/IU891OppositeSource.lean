import IU891OppositeTest

/-! Pull the second inversion test back through the actual canonical
shortening of the category output, retaining the supplier's input label. -/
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

variable {F L g : M.obj}

def PrefixDetection (W : Word M) (i k : N M) (s g L : M.obj) :=
  Big M (wordLaw W.w k) (fun p => Big M (law W.w k) (fun x =>
    Detect M L (read M (sectionAt W.w k g p) x) (read M (read M p i.v) s)))

theorem prefix_detection (e : i < k) (l : k < W.n) (h : PrefixDetection W i k s g L) :
    Big M W.full (fun p => Detect M L (read M g (trunc (S k) p)) (read M (read M p i.v) s)) := by
  have v := valid_le W.valid (Sle.mpr l)
  let P := fun q => Detect M L (read M g q) (read M (read M q i.v) s)
  have d : D (base M) P := detectD L ((V.const g).rd (V.root M))
    (((V.root M).rd (V.const _)).rd (V.const _))
  have b : Big M (wordLaw W.w (S k)) P := by
    rw [one_more v d]
    apply (wordUltra (valid_le W.valid (le_of_lt l))).mono h
    intro p _ hp
    apply (W.valid k l).2.mono hp
    intro x hx u
    unfold P
    rw [snoc_read _ _ e]
    rwa [section_read hx] at u
  have u := (keep_event (wordUltra W.valid) (wordUltra v)
    (prefix_map W.valid (Sle.mpr l)) d).mp b
  apply (wordUltra W.valid).mono u
  intro p hp a
  unfold P at a
  rwa [prefixGraph,rd_graph (truncV (Num.const _) (V.root M)) hp,
    trunc_read _ (trans e (next _))] at a

theorem source_detects {a : N M} (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (e : i < k) (l : k < W.n) (h : PrefixDetection W i k s g L)
    (factor : Factors W.w W.n (catOutput W T F a) (S k) g)
    (u : Supplies M W.full (priorAndBlock W.w W.n i) s F (position T.w T.n j t)) :
    Big M W.full (fun p => Detect M L (read M (coord T.w T.n a) (read M F p))
      (read M (position T.w T.n j t) (read M F p))) := by
  obtain ⟨A,b,d⟩ := Almost.both r.source (Almost.both r.source factor u) (prefix_detection e l h)
  refine ⟨A,b,fun p hp => ?_⟩
  obtain ⟨⟨eq,le⟩,x⟩ := d _ hp
  have z := (M.power_spec _ _).mp (r.source.1 _ b) _ hp
  rw [catOutput,observed_read z] at eq
  rw [prior_read ((mem_tuples _ _ _).mp z),snd_pair] at le
  rw [eq]
  exact detect_mono x le

def categoryShort (W T : Word M) (F : M.obj) (j : N M) :=
  canonical W.w W.n (IU882.Q M) (catOutput W T F j) (baseClass M) (S (catIndex W T F j))

theorem no_opposite_test (ad : AD M) (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (u : T.cat i) (v : T.site j t) (l : i < j) (a : ActiveSite W T F j t)
    (inverse : randIndex W T F j t < catIndex W T F i) :
    let b := randIndex W T F j t
    let s := supplier W T F b (M.ordered j.v t)
    ¬ ∃ L, NullOutputs (T.par j t) L ∧
      PrefixDetection W b (catIndex W T F i) s.v (categoryShort W T F i) L := by
  dsimp only
  rintro ⟨K,h,z⟩
  have c := (category_bound r u).2.2
  have e := supplier_property ad r (random_bound r v).2.2.1 a.1 v a.2
  have pos := source_detects r inverse c.1 z c.2.2.1 e.2.2
  have neg := opposite_filter ad r u v l h
  obtain ⟨_,_,w,d⟩ := Almost.witness r.source (Almost.both r.source pos neg)
  exact d w

end IU891.Ordered
