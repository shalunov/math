import JR.Core

/-! Analytic reachability via paths of a given finite length. -/
open Set Relation MeasureTheory
open InvariantsUniversality.HKLColoring

namespace JR

variable {Z : Type*}

def Walk (r : Z → Z → Prop) : ℕ → Z → Z → Prop :=
  Nat.rec (motive := fun _ => Z → Z → Prop) (fun a b => a = b)
    (fun _ prev a b => ∃ c, prev a c ∧ r c b)

theorem walk_iff {r : Z → Z → Prop} {a b : Z} :
    ReflTransGen r a b ↔ ∃ n, Walk r n a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ e ih =>
      obtain ⟨n, hw⟩ := ih
      exact ⟨n+1, _, hw, e⟩
  · rintro ⟨n, h⟩
    induction n generalizing b with
    | zero =>
      change a = b at h
      exact h ▸ ReflTransGen.refl
    | succ n ih =>
      obtain ⟨c, hc, he⟩ := h
      exact (ih hc).tail he

variable [TopologicalSpace Z] [PolishSpace Z]

theorem analytic_walk {r : Z → Z → Prop}
    (h : AnalyticSet {z : Z × Z | r z.1 z.2}) (n : ℕ) :
    AnalyticSet {z : Z × Z | Walk r n z.1 z.2} := by
  induction n with
  | zero =>
    let : MeasurableSpace (Z × Z) := borel _
    let : BorelSpace (Z × Z) := ⟨rfl⟩
    exact (isClosed_eq continuous_fst continuous_snd).measurableSet.analyticSet
  | succ n ih =>
    let l : (Z × Z) × Z → Z × Z := fun p => (p.1.1,p.2)
    let m : (Z × Z) × Z → Z × Z := fun p => (p.2,p.1.2)
    have hl : Continuous l := continuous_fst.fst.prodMk continuous_snd
    have hm : Continuous m := continuous_snd.prodMk continuous_fst.snd
    have ha := (analytic_inter (ih.preimage hl) (h.preimage hm)).image_of_continuous
      (continuous_fst : Continuous (Prod.fst : (Z × Z) × Z → Z × Z))
    convert ha using 1
    ext z
    constructor
    · rintro ⟨c,hc,he⟩
      exact ⟨(z,c), ⟨hc,he⟩, rfl⟩
    · rintro ⟨⟨u,c⟩, ⟨hc,he⟩, rfl⟩
      exact ⟨c,hc,he⟩

theorem analytic_reach {r : Z → Z → Prop}
    (h : AnalyticSet {z : Z × Z | r z.1 z.2}) :
    AnalyticSet {z : Z × Z | ReflTransGen r z.1 z.2} := by
  convert AnalyticSet.iUnion (analytic_walk h) using 1
  ext z
  rw [mem_iUnion]
  exact walk_iff

omit [PolishSpace Z] in
theorem analytic_union_pair {s t : Set Z} (hs : AnalyticSet s) (ht : AnalyticSet t) :
    AnalyticSet (s ∪ t) := by
  have he : s ∪ t = ⋃ b : Bool, if b then s else t := by
    ext z
    simp [or_comm]
  rw [he]
  exact AnalyticSet.iUnion fun b => by cases b <;> simp [hs,ht]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R M : Set (X × Y)} {p : X → Z} {q : Y → Z}

omit [PolishSpace Z] in
theorem analytic_edge (hR : AnalyticSet R) (hG : AnalyticSet (M ∩ R))
    (hp : Continuous p) (hq : Continuous q) :
    AnalyticSet {z : Z × Z | Edge R M p q z.1 z.2} := by
  have hl := hR.image_of_continuous ((hp.comp continuous_fst).prodMk (hq.comp continuous_snd))
  have hr := hG.image_of_continuous ((hq.comp continuous_snd).prodMk (hp.comp continuous_fst))
  convert analytic_union_pair hl hr using 1
  ext ⟨u,v⟩
  constructor
  · rintro (⟨x,y,h,rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩)
    · exact Or.inl ⟨(x,y),h,rfl⟩
    · exact Or.inr ⟨(x,y),h,rfl⟩
  · rintro (⟨⟨x,y⟩,h,e⟩ | ⟨⟨x,y⟩,h,e⟩)
    · exact Or.inl ⟨x,y,h,congrArg Prod.fst e,congrArg Prod.snd e⟩
    · exact Or.inr ⟨x,y,h,congrArg Prod.fst e,congrArg Prod.snd e⟩

end JR
