import IU222CompactPrefixLaw

/-! Disjoint coded compact cells have genuinely disjoint finite prefix hulls
at every sufficiently large internal horizon. Their observed child counts
therefore add exactly even if the observation itself is not prefix-local. -/
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.DigitPredictor
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 10800000
set_option maxRecDepth 7000

theorem prefixHull_descend {P : Real M → Prop} {m n : N M} (le : m ≤ n)
    {x : Real M} (h : PrefixHull P n x) : PrefixHull P m x := by
  obtain ⟨y,e,t⟩ := h
  have b : InCyl y (Cyl x n) := by rw [e]; exact own _ _
  exact ⟨y,cyl_eq ((agreeCyl b).mono le),t⟩

theorem compact_hull_avoids_stage (W : Real M) (j n : N M) {x : Real M}
    (h : PrefixHull (fun a => ¬OpenAt W j a) n x) : ¬stage W j n x := by
  obtain ⟨y,e,t⟩ := h
  have b : InCyl y (Cyl x n) := by rw [e]; exact own _ _
  exact fun q => t (stage_open _ (stageL _ _ _ _ _ (agreeCyl b) q))

theorem compact_hulls_separate (W V : Real M) (j k : N M)
    (dis : ∀ x, ¬OpenAt W j x → ¬OpenAt V k x → False) :
    ∃ h, ∀ n, h ≤ n → ∀ x, PrefixHull (fun a => ¬OpenAt W j a) n x →
      PrefixHull (fun a => ¬OpenAt V k a) n x → False := by
  let P := fun x => ¬OpenAt W j x
  let Q := fun x => ¬OpenAt V k x
  have sep : ∃ h, ∀ x, PrefixHull P h x → PrefixHull Q h x → False := by
    apply byContradiction
    intro no
    let F := fun n x => ¬stage W j n x ∧ ¬stage V k n x
    have dd : ChoiceDef M F := fun n x => (stageD (RV.const W) (Num.const j) n x).neg.and
      (stageD (RV.const V) (Num.const k) n x).neg
    have aa : AntitoneR F := fun _ _ l a h =>
      ⟨fun g => h.1 (stage_mono l a g),fun g => h.2 (stage_mono l a g)⟩
    have ll' (n) : Local n (F n) := fun x y d a =>
      ⟨(stageL _ _ _).neg x y d a.1,(stageL _ _ _).neg x y d a.2⟩
    have hh (n) : ∃ x, F n x := by
      apply byContradiction
      intro z
      exact no ⟨n,fun x a b => z ⟨x,compact_hull_avoids_stage W j n a,
        compact_hull_avoids_stage V k n b⟩⟩
    obtain ⟨x,t⟩ := nested dd aa ll' hh
    apply dis x
    · intro q
      obtain ⟨n,s⟩ := (covered _ _ _).mp q
      exact (t n).1 s
    · intro q
      obtain ⟨n,s⟩ := (covered _ _ _).mp q
      exact (t n).2 s
  obtain ⟨h,s⟩ := sep
  exact ⟨h,fun _ l x a b => s x (prefixHull_descend l a) (prefixHull_descend l b)⟩

theorem prefixHull_union (P Q : Real M → Prop) (n : N M) :
    PrefixHull (fun x => P x ∨ Q x) n = fun x => PrefixHull P n x ∨ PrefixHull Q n x := by
  funext x
  apply propext
  constructor
  · rintro ⟨y,e,h|h⟩
    · exact .inl ⟨y,e,h⟩
    · exact .inr ⟨y,e,h⟩
  · rintro (⟨y,e,h⟩|⟨y,e,h⟩)
    · exact ⟨y,e,.inl h⟩
    · exact ⟨y,e,.inr h⟩

theorem compact_counts_add (W V : Real M) (j k : N M)
    (dis : ∀ x, ¬OpenAt W j x → ¬OpenAt V k x → False) :
    ∃ h, ∀ n, h ≤ n →
      size (fun x => ¬OpenAt W j x ∨ ¬OpenAt V k x) n =
        plus (size (fun x => ¬OpenAt W j x) n) (size (fun x => ¬OpenAt V k x) n) := by
  obtain ⟨h,t⟩ := compact_hulls_separate W V j k dis
  let P := fun x => ¬OpenAt W j x
  let Q := fun x => ¬OpenAt V k x
  have dp : Region M P := fun x => (openR _ _ x).neg
  have dq : Region M Q := fun x => (openR _ _ x).neg
  refine ⟨h,fun n le => ?_⟩
  calc
    size (fun x => P x ∨ Q x) n = size (PrefixHull (fun x => P x ∨ Q x) n) n :=
      (prefixHull_count _ _).symm
    _ = plus (size (PrefixHull P n) n) (size (PrefixHull Q n) n) := by
      apply size_add (prefixHullR dp n) (prefixHullR dq n) (prefixHullL P n) (t n le)
      intro x
      rw [prefixHull_union]
    _ = _ := by rw [prefixHull_count,prefixHull_count]

theorem compact_inter_local (W : Real M) (j : N M) {P : Real M → Prop} {n : N M}
    (p : Region M P) (loc : Local n P) :
    ∃ V : Real M, ∀ x, ¬OpenAt V 0 x ↔ ¬OpenAt W j x ∧ P x := by
  obtain ⟨V,v⟩ := solo_open (P:=fun x => OpenAt W j x ∨ ¬P x)
    (fun x => (openR _ _ x).or (p x).neg)
    ((openO _ _).either loc.neg.overt)
  exact ⟨V,fun x => by rw [v,not_or,not_not]⟩

def CompactCell (G : M.obj) (W o x : Real M) (m n : N M) (z : Real M) :=
  ¬OpenAt W 0 z ∧ Cell G o x m n z

def CompactDigit (G : M.obj) (W o x : Real M) (m n b : N M) (z : Real M) :=
  CompactCell G W o x m n z ∧ bit z n = b

theorem compact_observation_digit_split (G : M.obj) (W V o x : Real M)
    (row m n : N M)
    (code : ∀ z, ¬OpenAt V row z ↔ ¬OpenAt W 0 z ∧ Observed G o m z) :
    ∃ h, ∀ L, h ≤ L → size (CompactCell G W o x m n) L =
      plus (size (CompactDigit G W o x m n 0) L) (size (CompactDigit G W o x m n 1) L) := by
  have close (b : N M) : ∃ U : Real M, ∀ z, ¬OpenAt U 0 z ↔ CompactDigit G W o x m n b z := by
    let P := fun z => Agree z x n ∧ bit z n = b
    have p : Region M P := fun z => (agreeD z (RV.const x) (Num.const n)).and
      ((bitD z (Num.const n)).eq (Num.const b))
    have loc : Local (S n) P := fun a c e t =>
      ⟨fun i hi => (e i (trans hi (next n))).symm.trans (t.1 i hi),(e _ (next n)).symm.trans t.2⟩
    obtain ⟨U,u⟩ := compact_inter_local V row p loc
    refine ⟨U,fun z => ?_⟩
    rw [u,code]
    unfold P CompactDigit CompactCell Cell
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,b,c⟩,d⟩,fun ⟨⟨a,b,c⟩,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩
  obtain ⟨L,l⟩ := close 0
  obtain ⟨R,r⟩ := close 1
  have dis (z) (a : ¬OpenAt L 0 z) (b : ¬OpenAt R 0 z) : False :=
    nz (((r z).mp b).2.symm.trans ((l z).mp a).2)
  have left : (fun z => ¬OpenAt L 0 z) = CompactDigit G W o x m n 0 :=
    funext fun z => propext (l z)
  have right : (fun z => ¬OpenAt R 0 z) = CompactDigit G W o x m n 1 :=
    funext fun z => propext (r z)
  have whole : (fun z => ¬OpenAt L 0 z ∨ ¬OpenAt R 0 z) = CompactCell G W o x m n := by
    funext z; apply propext
    rw [l z,r z]
    constructor
    · exact fun a => a.elim And.left And.left
    · intro a
      unfold CompactDigit bit
      by_cases b : M.mem n.v z.v <;> simp [b,a]
  rw [← left,← right,← whole]
  exact compact_counts_add L R 0 0 dis

end IU222FO.DigitPredictor
