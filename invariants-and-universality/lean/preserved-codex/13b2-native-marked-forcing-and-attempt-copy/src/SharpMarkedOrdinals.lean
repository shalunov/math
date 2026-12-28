import SharpMarkedOrdinalSegment
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

private theorem sharp_no_self (x : V.obj) (xx : V.mem x x) : False := by
  have xin : V.mem x (V.singleton x) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨y,yin,least⟩ := V.laws.foundation (V.singleton x) (nonempty_set xin)
  have eq := ((V.laws.pair_spec _ _ _).mp yin).elim id id
  subst y
  exact least x xx xin

def sharpStageOrdinals (V : ZFCModel.{0}) (F i : V.obj) : Prop :=
  ∀ z, V.atPair F i z → ∀ x, V.Ordinal x → (V.mem x z ↔ V.mem x i)

theorem sharp_stage_ordinals_def (V : ZFCModel.{0}) (F i : Nat) :
    V.D (fun s => sharpStageOrdinals V (s F) (s i)) := by
  unfold sharpStageOrdinals
  apply D.every
  apply D.imp (D.atPair V (F+1) (i+1) 0)
  apply D.every
  exact (dRankOrdinal V 0).imp ((D.atom V 0 1).iff (D.atom V 0 (i+2)))

theorem sharp_marked_stage_ordinals {a F Par : V.obj} (oa : V.Ordinal a)
    (hist : relativeHistory V (sharpMarkedDefBase V Par) a F) :
    sharpStageOrdinals V F a := by
  have stage := sharp_marked_stages_good oa hist
  obtain ⟨dom,Ran,rfl,m,rule⟩ := hist
  have os := sharp_succ_ordinal oa
  obtain ⟨B,rb⟩ := V.cut (V.succ a) (V.env F)
    (fun s => ¬ sharpStageOrdinals V (s 1) (s 0)) ((sharp_stage_ordinals_def V 1 0).neg)
  change ∀ i, V.mem i B ↔ V.mem i (V.succ a) ∧ ¬ sharpStageOrdinals V F i at rb
  by_contra bad
  have aB := (rb _).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),bad⟩
  obtain ⟨n,hn,min⟩ := V.laws.foundation B (nonempty_set aB)
  obtain ⟨hnA,fail⟩ := (rb n).mp hn
  have good (i : V.obj) (h : V.mem i n) : sharpStageOrdinals V F i :=
    Classical.byContradiction fun no => min i h ((rb _).mpr ⟨os.1 _ hnA _ h,no⟩)
  have on := ord_mem os hnA
  apply fail
  intro z ez x ox
  have rr := rule _ _ ez
  by_cases succ : ∃ b, V.mem b n ∧ n = V.succ b
  · obtain ⟨b,hb,be⟩ := succ
    have hbA := os.1 _ hnA _ hb
    have ob := ord_mem on hb
    have bb := (m.2 _ hbA).2
    have step := rr.1 _ _ hb be bb
    have trans := (stage _ _ bb).1
    have same := good b hb _ bb
    obtain ⟨segment,segz,rs⟩ := sharp_marked_def_ordinal_segment step trans
    have es : segment = b := V.laws.ext _ _ fun y => by
      refine (rs y).trans ?_
      exact ⟨fun ⟨ys,oy⟩ => (same y oy).mp ys,fun yb =>
        ⟨(same y (ord_mem ob yb)).mpr yb,ord_mem ob yb⟩⟩
    rw [be,V.mem_succ]
    constructor
    · intro h
      rcases sharp_ordinal_trichotomy ox ob with e|e|e
      · exact .inr e
      · exact .inl e
      · have bs := sharp_marked_def_base_only_subsets step _ h _ e
        exact (sharp_no_self _ ((same _ ob).mp bs)).elim
    · rintro (h|rfl)
      · exact sharp_marked_def_base_contains_transitive step trans _ ((same _ ox).mpr h)
      · exact es ▸ segz
  · have lim := rr.2 succ
    constructor
    · intro h
      obtain ⟨b,v,hb,ev,xv⟩ := (lim _).mp h
      exact on.1 _ hb _ ((good _ hb _ ev _ ox).mp xv)
    · intro xn
      have sn := sharp_succ_ordinal ox
      have h : V.mem (V.succ x) n := by
        rcases sharp_ordinal_trichotomy sn on with e|h|h
        · exact (succ ⟨x,xn,e.symm⟩).elim
        · exact h
        · rcases (V.mem_succ _ _).mp h with nx|eq
          · exact (sharp_no_self _ (on.1 _ xn _ nx)).elim
          · exact (sharp_no_self _ (eq ▸ xn)).elim
      have hA := os.1 _ hnA _ h
      have e := (m.2 _ hA).2
      exact (lim _).mpr ⟨_,_,h,e,(good _ h _ e _ ox).mpr ((V.mem_succ _ _).mpr (.inr rfl))⟩

theorem sharp_literal_constructible_all_ordinals (V : ZFCModel.{0}) (Par : V.obj)
    {x : V.obj} (ox : V.Ordinal x) : sharpLiteralConstructible V Par x := by
  have o := sharp_succ_ordinal ox
  obtain ⟨F,h⟩ := sharp_actual_marked_history_base V Par (V.succ x) o
  obtain ⟨dom,Ran,eq,m,rule⟩ := h
  have he : V.mem (V.succ x) dom := eq.symm ▸ (V.mem_succ _ _).mpr (.inr rfl)
  have e := (m.2 _ he).2
  have hF : relativeHistory V (sharpMarkedDefBase V Par) (V.succ x) F := ⟨dom,Ran,eq,m,rule⟩
  exact ⟨_,_,o,⟨F,hF,e⟩,(sharp_marked_stage_ordinals o hF _ e _ ox).mpr
    ((V.mem_succ _ _).mpr (.inr rfl))⟩

end IU13B2.Dyadic.InternalTree.Loom
