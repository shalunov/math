import SharpActualEMBoundedModel
import SharpActualEMMarkRow
import SharpActualEMOrdinalRow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Par U W : V.obj}

-- These two elementary facts are the corresponding V33 results from
-- SharpGroundCumulative and SharpMarkedTransitive, with disjoint names.
theorem sharp_em_succ_ordinal {a : V.obj} (oa : V.Ordinal a) : V.Ordinal (V.succ a) := by
  constructor
  · intro x hx y hy
    apply (V.mem_succ _ _).mpr
    rcases (V.mem_succ _ _).mp hx with xa|rfl
    · exact .inl (oa.1 _ xa _ hy)
    · exact .inl hy
  constructor
  · intro i hi
    rcases (V.mem_succ _ _).mp hi with e|rfl
    · exact oa.2.1 _ e
    · exact oa.1
  · intro x y hx hy
    rcases (V.mem_succ _ _).mp hx with e|rfl
    · rcases (V.mem_succ _ _).mp hy with g|rfl
      · exact oa.2.2 _ _ e g
      · exact .inr (.inl e)
    · rcases (V.mem_succ _ _).mp hy with g|rfl
      · exact .inr (.inr g)
      · exact .inl rfl

theorem sharp_em_marked_def_base_only_subsets (step : sharpMarkedDefBase V Par U W) :
    ∀ y, V.mem y W → V.sub y U := by
  rcases step with ⟨rfl,rfl⟩|⟨_,w⟩
  · intro y hy x hx
    have e := ((V.laws.pair_spec _ _ _).mp hy).elim id id
    rw [e] at hx
    exact hx
  · unfold sharpLiteralMarkedDef at w
    obtain ⟨p,c,el,er,ml,mr,mk,fl,fr,bdy,syn,dec⟩ := w
    unfold sharpDecodedDef at dec
    obtain ⟨E,D,Rank,A,L,R,Q,H,Entry,S,T,env,nodes,rank,children,atom,quant,left,right,body,input,eval,entrydef,terminal,final⟩ := dec
    intro y hy x hx
    obtain ⟨i,hi,read⟩ := (final y).mp hy
    obtain ⟨u,rd⟩ := (read x).mp hx
    exact u

theorem sharp_em_transitive_subordinal {a b : V.obj} (oa : V.isTrans a)
    (ob : V.Ordinal b) (sub : V.sub a b) : a = b ∨ V.mem a b := by
  by_cases eq : a = b
  · exact .inl eq
  obtain ⟨N,r⟩ := V.cut b (V.env a) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
  change ∀ x, V.mem x N ↔ V.mem x b ∧ ¬ V.mem x a at r
  have ne : N ≠ V.empty := by
    intro h
    apply eq
    apply V.laws.ext
    exact fun x => ⟨sub _,fun xb => Classical.byContradiction fun no =>
      V.laws.empty_spec x (h ▸ (r _).mpr ⟨xb,no⟩)⟩
  obtain ⟨x,xn,min⟩ := V.laws.foundation N ne
  obtain ⟨xb,xa⟩ := (r _).mp xn
  have ax : a = x := by
    apply V.laws.ext
    intro y
    refine ⟨fun ya => ?_,fun yx => Classical.byContradiction (fun no =>
      min y yx ((r _).mpr ⟨ob.1 _ xb _ yx,no⟩))⟩
    rcases ob.2.2 _ _ (sub _ ya) xb with yx|yx|xy
    · exact (xa (yx ▸ ya)).elim
    · exact yx
    · exact (xa (oa _ ya _ xy)).elim
  exact .inr (ax.symm ▸ xb)

theorem sharp_em_succ_le {a b : V.obj} (oa : V.Ordinal a) (ob : V.Ordinal b)
    (ab : V.mem a b) : V.succ a = b ∨ V.mem (V.succ a) b := by
  apply sharp_em_transitive_subordinal (sharp_em_succ_ordinal oa).1 ob
  exact fun x h => ((V.mem_succ _ _).mp h).elim (fun xa => ob.1 _ ab _ xa)
    (fun e => e.symm ▸ ab)

def sharpEMStage (V : ZFCModel.{0}) (F i : V.obj) : Prop :=
  ∀ x, V.atPair F i x → V.isTrans x ∧
    (∀ b y, V.mem b i → V.atPair F b y → V.sub y x) ∧
    ∀ z, V.Ordinal z → (V.mem z x ↔ V.mem z i)

/-- Simultaneous induction inside one literal history. Every stage has
the expected ordinal segment, and larger stages include the earlier ones. -/
theorem sharp_actual_em_history_stages {F a : V.obj} (oa : V.Ordinal a)
    (hist : relativeHistory V (sharpMarkedDefBase V Par) a F) :
    ∀ i, V.mem i (V.succ a) → sharpEMStage V F i := by
  obtain ⟨_,_,rfl,m,rule⟩ := hist
  have os := sharp_em_succ_ordinal oa
  obtain ⟨N,r⟩ := V.cut (V.succ a) (V.env F)
    (fun s => ¬ sharpEMStage V (s 1) (s 0))
    (by unfold sharpEMStage Sets.Ordinal Sets.isTrans Sets.sub; int16410)
  change ∀ i, V.mem i N ↔ V.mem i (V.succ a) ∧ ¬ sharpEMStage V F i at r
  intro i ia
  apply Classical.byContradiction
  intro no
  obtain ⟨n,nn,min⟩ := V.laws.foundation N (nonempty_set ((r i).mpr ⟨ia,no⟩))
  obtain ⟨na,bad⟩ := (r _).mp nn
  have good (j : V.obj) (jn : V.mem j n) : sharpEMStage V F j :=
    Classical.byContradiction fun jbad => min _ jn ((r _).mpr ⟨os.1 _ na _ jn,jbad⟩)
  have on := ord_mem os na
  apply bad
  intro U u
  by_cases succ : ∃ b, V.mem b n ∧ n = V.succ b
  · obtain ⟨b,bn,e⟩ := succ
    have eb := (m.2 _ (os.1 _ na _ bn)).2
    have ob := ord_mem on bn
    obtain ⟨tr,inc,seg⟩ := good b bn _ eb
    have step := (rule _ _ u).1 b _ bn e eb
    have keep := sharp_em_marked_def_base_contains_transitive step tr
    have sub := sharp_em_marked_def_base_only_subsets step
    obtain ⟨B,bu,br⟩ := sharp_em_marked_def_ordinal_segment step tr
    have eq : B = b := V.laws.ext _ _ fun y => (br y).trans
      ⟨fun ⟨h,oy⟩ => (seg y oy).mp h,
        fun h => ⟨(seg y (ord_mem ob h)).mpr h,ord_mem ob h⟩⟩
    refine ⟨fun x xu y yx => keep _ (sub _ xu _ yx),?_,?_⟩
    · intro j Y jn jy x xy
      apply keep
      rw [e] at jn
      rcases (V.mem_succ _ _).mp jn with jb|rfl
      · exact inc _ _ jb jy _ xy
      · rwa [map_at m jy]
    · intro x ox
      rw [e,V.mem_succ]
      constructor
      · intro xu
        have xb : V.sub x b := fun y yx => (seg _ (ord_mem ox yx)).mp (sub _ xu _ yx)
        exact (sharp_em_transitive_subordinal ox.1 ob xb).symm
      · exact fun h => h.elim (fun xb => keep _ ((seg _ ox).mpr xb))
          (fun h => (eq.trans h.symm) ▸ bu)
  · have lim := (rule _ _ u).2 succ
    refine ⟨?_,fun b Y bn by' x xy => (lim _).mpr ⟨b,Y,bn,by',xy⟩,?_⟩
    · intro x xu y yx
      obtain ⟨b,Y,bn,by',xy⟩ := (lim _).mp xu
      exact (lim _).mpr ⟨b,Y,bn,by',(good b bn _ by').1 _ xy _ yx⟩
    · intro x ox
      constructor
      · intro xu
        obtain ⟨b,Y,bn,by',xy⟩ := (lim _).mp xu
        exact on.1 _ bn _ (((good b bn _ by').2.2 x ox).mp xy)
      · intro xn
        rcases sharp_em_succ_le ox on xn with e|sn
        · exact (succ ⟨x,xn,e.symm⟩).elim
        have es := (m.2 _ (os.1 _ na _ sn)).2
        exact (lim _).mpr ⟨_,_,sn,es,((good _ sn _ es).2.2 _ ox).mpr
          ((V.mem_succ _ _).mpr (.inr rfl))⟩

/-- Compute the exact initial segment and the whole named predicate from the
same actual history, even when the target has nonstandard internal height. -/
theorem sharp_actual_em_history_mark {γ a : V.obj}
    (ag : V.sub Par γ) (oa : V.Ordinal a) (ga : V.mem γ a)
    (level : relativeLast V (sharpMarkedDefBase V Par) a U) :
    V.isTrans U ∧ V.mem Par U ∧ V.sub a U ∧
      ∀ x, V.Ordinal x → (V.mem x U ↔ V.mem x a) := by
  obtain ⟨F,hist,last⟩ := level
  have stages := sharp_actual_em_history_stages oa hist
  obtain ⟨tr,inc,seg⟩ := stages a ((V.mem_succ _ _).mpr (.inr rfl)) _ last
  refine ⟨tr,?_,fun i ia => (seg _ (ord_mem oa ia)).mpr ia,seg⟩
  obtain ⟨_,_,rfl,m,rule⟩ := hist
  have og := ord_mem oa ga
  have gs : V.mem γ (V.succ a) := (V.mem_succ _ _).mpr (.inl ga)
  have eg := (m.2 _ gs).2
  have low := (stages _ gs _ eg).2.2
  have sh := sharp_em_succ_le og oa ga
  have es := (m.2 _ ((V.mem_succ _ _).mpr sh.symm)).2
  have step := (rule _ _ es).1 _ _ ((V.mem_succ _ _).mpr (.inr rfl)) rfl eg
  obtain ⟨Z,zs,zr⟩ := sharp_em_marked_intersect_parameter step
  have eq : Z = Par := V.laws.ext _ _ fun x => (zr x).trans
    ⟨And.right,fun xa => ⟨(low _ (ord_mem og (ag _ xa))).mpr (ag _ xa),xa⟩⟩
  rw [eq] at zs
  rcases sh with e|sa
  · rw [e,map_at m last] at zs
    exact zs
  · exact inc _ _ sa es _ zs

theorem sharp_actual_em_history_level {γ a : V.obj}
    (ag : V.sub Par γ) (oa : V.Ordinal a) (ga : V.mem γ a) :
    ∃ U, relativeLast V (sharpMarkedDefBase V Par) a U ∧ V.isTrans U ∧
      V.mem Par U ∧ V.sub a U ∧ ∀ x, V.Ordinal x → (V.mem x U ↔ V.mem x a) := by
  obtain ⟨F,hist⟩ := sharp_actual_marked_history_base V Par a oa
  have level : relativeLast V (sharpMarkedDefBase V Par) a (V.app F a) := by
    refine ⟨F,hist,?_⟩
    obtain ⟨_,_,rfl,m,_⟩ := hist
    exact (m.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2
  exact ⟨_,level,sharp_actual_em_history_mark ag oa ga level⟩

end IU13B2.Dyadic.InternalTree.Loom
