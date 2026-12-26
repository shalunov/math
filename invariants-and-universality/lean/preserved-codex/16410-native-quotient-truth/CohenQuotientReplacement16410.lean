import GroundRankStages16410

/-! Formula-uniform Collection and functional Replacement on the very
same supplied Cohen quotient. The ground witness bound is the union
of least internal stage sets; no individual name is chosen externally. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000

namespace IU16410.CohenRealization
open IU11121.Forcing ZFCModel BinaryNames
variable {V : ZFCModel.{0}}

abbrev GroundRelation (V : ZFCModel.{0}) := (Nat → V.obj) → V.obj → V.obj → Prop

def InternallyCodedRelation (V : ZFCModel.{0}) (R : GroundRelation V) : Prop :=
  ∀ (ι : Nat → Nat) (i j : Nat), V.D (fun s => R (fun n => s (ι n)) (s i) (s j))

private def Hits (V : ZFCModel.{0}) (R : GroundRelation V) (e : Nat → V.obj) (z a : V.obj) : Prop :=
  V.Ordinal a ∧ ∃ B y, RankStage V a B ∧ V.mem y B ∧ R e z y

private theorem dHits {R : GroundRelation V} (d : InternallyCodedRelation V R)
    (ι : Nat → Nat) (z a : Nat) :
    V.D (fun s => Hits V R (fun i => s (ι i)) (s z) (s a)) := by
  unfold Hits
  apply D.both (dRankOrdinal V a)
  apply D.some
  apply D.some
  exact (dRankStage V (a+2) 1).both ((D.atom V 0 1).both (d (fun i => ι i+2) (z+2) 0))

private def LeastHit (V : ZFCModel.{0}) (R : GroundRelation V) (e : Nat → V.obj) (z a : V.obj) : Prop :=
  Hits V R e z a ∧ ∀ b, V.mem b a → ¬ Hits V R e z b

private theorem dLeastHit {R : GroundRelation V} (d : InternallyCodedRelation V R)
    (ι : Nat → Nat) (z a : Nat) :
    V.D (fun s => LeastHit V R (fun i => s (ι i)) (s z) (s a)) := by
  unfold LeastHit
  apply D.both (dHits d ι z a)
  apply D.every
  exact (D.atom V 0 (a+1)).imp (dHits d (fun i => ι i+1) (z+1) 0).neg

private theorem least_hit {R : GroundRelation V} (d : InternallyCodedRelation V R)
    (cover : TransitiveCover V) (e : Nat → V.obj) (z : V.obj) (h : ∃ y, R e z y) :
    ∃! a, LeastHit V R e z a := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨b,bOrd,stage⟩ := stage_member_some_ordinal cover y
  obtain ⟨S,sc,_⟩ := rank_stage_exists V b
  have bh : Hits V R e z b := ⟨bOrd,S,y,sc,(sc y).mpr stage,hy⟩
  obtain ⟨B,code⟩ := V.cut (V.succ b) (push z e) _
    (dHits d (fun i => i+2) 1 0)
  have read (x) : V.mem x B ↔ V.mem x (V.succ b) ∧ Hits V R e z x := code x
  have bB := (read _).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),bh⟩
  obtain ⟨a,aB,min⟩ := V.laws.foundation B (nonempty_set bB)
  obtain ⟨ab,ah⟩ := (read a).mp aB
  have lowest : LeastHit V R e z a := by
    refine ⟨ah,fun t ta th => min t ta ((read _).mpr ⟨?_,th⟩)⟩
    apply (V.mem_succ _ _).mpr
    exact .inl (((V.mem_succ b a).mp ab).elim (fun m => bOrd.1 a m t ta) (fun eq => eq ▸ ta))
  refine ⟨a,lowest,fun t th => ?_⟩
  rcases V.ord_compare ah.1 th.1.1 with subTA|atT
  · rcases V.ord_compare th.1.1 ah.1 with subAT|tA
    · exact V.laws.ext _ _ fun w => ⟨subTA w,subAT w⟩
    · exact (lowest.2 t tA th.1).elim
  · exact (th.2 a atT ah).elim

private def SelectedStage (V : ZFCModel.{0}) (R : GroundRelation V)
    (e : Nat → V.obj) (z B : V.obj) : Prop :=
  ∃ a, LeastHit V R e z a ∧ RankStage V a B

private theorem dSelectedStage {R : GroundRelation V} (d : InternallyCodedRelation V R)
    (ι : Nat → Nat) (z B : Nat) :
    V.D (fun s => SelectedStage V R (fun i => s (ι i)) (s z) (s B)) := by
  unfold SelectedStage
  apply D.some
  exact (dLeastHit d (fun i => ι i+1) (z+1) 0).both (dRankStage V 0 (B+1))

/-- Uniform witness collection in the ground, with no supplied rank
provider. An actual ground subset filters inputs with any witness;
Replacement collects the least-stage objects, not chosen witnesses. -/
theorem ground_internal_witness_bound (cover : TransitiveCover V)
    {R : GroundRelation V} (d : InternallyCodedRelation V R)
    (e : Nat → V.obj) (A : V.obj) :
    ∃ W, ∀ z, V.mem z A → (∃ y, R e z y) → ∃ y, V.mem y W ∧ R e z y := by
  have de : V.D (fun s => ∃ y, R (fun i => s (i+1)) (s 0) y) := by
    apply D.some
    exact d (fun i => i+2) 1 0
  obtain ⟨C,cut⟩ := V.cut A e _ de
  have read (z) : V.mem z C ↔ V.mem z A ∧ ∃ y, R e z y := cut z
  obtain ⟨φ,code⟩ := dSelectedStage d (fun i => i+2) 1 0
  have total (z) (hz : V.mem z C) : ∃! B, SelectedStage V R e z B := by
    obtain ⟨a,least,unique⟩ := least_hit d cover e z ((read z).mp hz).2
    obtain ⟨B,stage,stageUnique⟩ := rank_stage_exists V a
    refine ⟨B,⟨a,least,stage⟩,fun S ⟨b,l,bs⟩ => ?_⟩
    obtain rfl := unique b l
    exact stageUnique S bs
  obtain ⟨K,range⟩ := V.laws.replacement φ e C (by
    intro z hz
    obtain ⟨B,h,u⟩ := total z hz
    exact ⟨B,(code _).mpr h,fun w hw => u w ((code _).mp hw)⟩)
  refine ⟨V.sUnion K,fun z hz h => ?_⟩
  have zC := (read z).mpr ⟨hz,h⟩
  obtain ⟨B,⟨a,le,stage⟩,_⟩ := total z zC
  have bK := (range B).mpr ⟨z,zC,(code _).mpr ⟨a,le,stage⟩⟩
  obtain ⟨_,S,y,ss,yS,ry⟩ := le.1
  have yB := (stage y).mpr ((ss y).mp yS)
  exact ⟨y,(V.laws.union_spec _ _).mpr ⟨B,bK,yB⟩,ry⟩

private def ForceWitness (V : ZFCModel.{0}) (φ : Formula) : GroundRelation V :=
  fun e z w => ∃ p u, z = V.ordered u p ∧
    CodeForces V (e 0) (push w (push u (fun i => e (i+1)))) φ p

private theorem dForceWitness (V : ZFCModel.{0}) (φ : Formula) :
    InternallyCodedRelation V (ForceWitness V φ) := by
  intro ι z w
  unfold ForceWitness
  apply D.some
  apply D.some
  apply D.both (D.orderedEq V (z+2) 0 1)
  refine (dCodeForces V φ (ι 0+2) 1 (fun | 0 => w+2 | 1 => 0 | i+2 => ι (i+1)+2)).congr ?_
  intro s
  have eq : (fun i => s ((fun | 0 => w+2 | 1 => 0 | j+2 => ι (j+1)+2) i)) =
      push (s (w+2)) (push (s 0) (fun i => s (ι (i+1)+2))) := by
    funext i
    rcases i with _|(_|_) <;> rfl
  rw [eq]

/-- One actual ground set bounds witnesses for ANY possible child
name and valid condition. The witness still forces the SAME formula
at the SAME condition, rather than only at a later refinement. -/
theorem cohen_forcing_witness_bound (cover : TransitiveCover V) (P a : V.obj)
    (φ : Formula) (s : Nat → V.obj) :
    ∃ W, ∀ u p, V.mem u (childBound V a) → V.mem p P →
      (∃ w, CodeForces V P (push w (push u s)) φ p) →
      ∃ w, V.mem w W ∧ CodeForces V P (push w (push u s)) φ p := by
  obtain ⟨A,prod⟩ := V.cartesian (childBound V a) P
  obtain ⟨W,hW⟩ := ground_internal_witness_bound cover (dForceWitness V φ) (push P s) A
  refine ⟨W,fun u p hu hp h => ?_⟩
  obtain ⟨v,hv⟩ := h
  have zA := (prod (V.ordered u p)).mpr ⟨u,p,hu,hp,rfl⟩
  obtain ⟨w,b,q,j,e,f⟩ := hW _ zA ⟨v,p,u,rfl,hv⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact ⟨w,b,f⟩

private def CollectionEntry (V : ZFCModel.{0}) (P W a w p : V.obj)
    (φ : Formula) (s : Nat → V.obj) : Prop :=
  V.mem w W ∧ V.mem p P ∧ ∃ u, Reads V P p u a ∧ CodeForces V P (push w (push u s)) φ p

private theorem collection_name (V : ZFCModel.{0}) (P W a : V.obj)
    (φ : Formula) (s : Nat → V.obj) :
    ∃ b, ∀ w p, V.atPair b w p ↔ CollectionEntry V P W a w p φ s := by
  let par := push P (push W (push a s))
  refine bounded_name V W P par
    (fun e => CollectionEntry V (e 2) (e 3) (e 4) (e 0) (e 1) φ (fun i => e (i+5))) ?_
    (fun _ _ h => ⟨h.1,h.2.1⟩)
  unfold CollectionEntry
  apply D.both (D.atom V 0 6)
  apply D.both (D.atom V 1 5)
  apply D.some
  apply D.both (dReads V 6 2 0 8)
  refine (dCodeForces V φ 6 2 (fun | 0 => 1 | 1 => 0 | i+2 => i+9)).congr ?_
  intro e
  have eq : (fun i => e ((fun | 0 => 1 | 1 => 0 | j+2 => j+9) i)) =
      push (e 1) (push (e 0) (fun i => e (i+9))) := by
    funext i
    rcases i with _|(_|_) <;> rfl
  rw [eq]
  change CodeForces V (e 6) (push (e 1) (push (e 0) (fun i => e (i+9)))) φ (e 2) ↔
    CodeForces V (e 6) (push (e 1) (push (e 0) (fun i => e ((i+3)+5+1)))) φ (e 2)
  simp only [Nat.add_assoc]

private theorem names_push2 {F : GenericFilter V} (g : GenericOnAdd F) (w u : V.obj)
    (s : Nat → V.obj) :
    g.name ∘ push w (push u s) = push (g.name w) (push (g.name u) (g.name ∘ s)) := by
  funext i
  rcases i with _|(_|_) <;> rfl

/-- One set in the fixed quotient catches a genuine witness for every
member which has any witness, and all its members are honest witnesses
for some member of the source. This does not assume totality or uniqueness. -/
theorem cohen_quotient_collection_named (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (φ : Formula) (s : Nat → V.obj) (a : V.obj) :
    ∃ b : g.Domain,
      (∀ x, g.mem x (g.name a) → (∃ y, φ.holds g.mem (push y (push x (g.name ∘ s)))) →
        ∃ y, g.mem y b ∧ φ.holds g.mem (push y (push x (g.name ∘ s)))) ∧
      (∀ y, g.mem y b → ∃ x, g.mem x (g.name a) ∧
        φ.holds g.mem (push y (push x (g.name ∘ s)))) := by
  obtain ⟨P,hP⟩ := V.poset
  obtain ⟨W,hW⟩ := cohen_forcing_witness_bound cover P a φ s
  obtain ⟨b,entries⟩ := collection_name V P W a φ s
  refine ⟨g.name b,?_ ,?_⟩
  · intro x hx witness
    obtain ⟨u,t,tF,tu,rfl⟩ := (g.members x a).mp hx
    obtain ⟨y,hy⟩ := witness
    obtain ⟨v,rfl⟩ : ∃ v : V.obj, g.name v = y :=
      Quotient.inductionOn y (fun v => ⟨v,rfl⟩)
    rw [← names_push2] at hy
    obtain ⟨q,qF,vq⟩ := (g.truth (push v (push u s)) φ).mp hy
    obtain ⟨p,pF,pt,pq⟩ := F.directed t q tF qF
    have pv := F.condition _ pF
    have pP := (hP _).mpr pv
    have link : IU11121.Forcing.Refines (addOrder V) p q := ⟨pv,F.condition _ qF,pq⟩
    obtain ⟨w,wW,wp⟩ := hW u p (childBound_has tu) pP ⟨v,
      (codeForces_iff cover hP φ _ pv).mpr (monotone (addOrder V) _ φ vq link)⟩
    have row : Reads V P p u a := ⟨t,⟨pP,(hP _).mpr (F.condition _ tF),pt⟩,tu⟩
    have sat := (truth_by_code cover hP g φ (push w (push u s))).mpr ⟨p,pF,wp⟩
    rw [names_push2] at sat
    exact ⟨g.name w,(g.members _ _).mpr ⟨w,p,pF,(entries _ _).mpr ⟨wW,pP,u,row,wp⟩,rfl⟩,sat⟩
  · intro y hy
    obtain ⟨w,p,pF,row,rfl⟩ := (g.members y b).mp hy
    obtain ⟨_,_,u,read,wp⟩ := (entries _ _).mp row
    obtain ⟨t,tF,tu⟩ := read_weaker hP pF read
    have sat := (truth_by_code cover hP g φ (push w (push u s))).mpr ⟨p,pF,wp⟩
    rw [names_push2] at sat
    exact ⟨g.name u,(g.members _ _).mpr ⟨u,t,tF,tu,rfl⟩,sat⟩

/-- Strong Collection for every formula and every quotient parameter
assignment, with both domain coverage and absence of extraneous values. -/
theorem cohen_quotient_collection (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (φ : Formula) (s : Nat → g.Domain) (a : g.Domain) :
    ∃ b : g.Domain,
      (∀ x, g.mem x a → (∃ y, φ.holds g.mem (push y (push x s))) →
        ∃ y, g.mem y b ∧ φ.holds g.mem (push y (push x s))) ∧
      (∀ y, g.mem y b → ∃ x, g.mem x a ∧ φ.holds g.mem (push y (push x s))) := by
  have surj (z : g.Domain) : ∃ u : V.obj, g.name u = z :=
    Quotient.inductionOn z (fun u => ⟨u,rfl⟩)
  choose reps rep using fun i : Nat => surj (s i)
  have eq : g.name ∘ reps = s := funext rep
  rw [← eq]
  exact Quotient.inductionOn a (cohen_quotient_collection_named cover g φ reps)

/-- The literal functional Replacement schema field of the original
Sets.ZFC for the same concrete quotient. Both directions of the image
characterization hold, for arbitrary formulas and assignments. -/
theorem cohen_quotient_replacement (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (φ : Formula) (s : Nat → g.Domain) (a : g.Domain)
    (func : ∀ x, g.mem x a → ∃ y, φ.holds g.mem (push y (push x s)) ∧
      ∀ z, φ.holds g.mem (push z (push x s)) → z = y) :
    ∃ b : g.Domain, ∀ y, g.mem y b ↔ ∃ x, g.mem x a ∧ φ.holds g.mem (push y (push x s)) := by
  obtain ⟨b,catches,honest⟩ := cohen_quotient_collection cover g φ s a
  refine ⟨b,fun y => ⟨honest y,?_⟩⟩
  rintro ⟨x,xa,xy⟩
  obtain ⟨z,zb,xz⟩ := catches x xa ⟨y,xy⟩
  obtain ⟨w,_,unique⟩ := func x xa
  exact (unique z xz |>.trans (unique y xy).symm) ▸ zb

theorem cohen_ordinary_filter_replacement (cover : TransitiveCover V) (F : GenericFilter V) :
    let g := ordinary_cohen_filter_is_truth_ready cover F
    ∀ (φ : Formula) (s : Nat → g.Domain) a,
      (∀ x, g.mem x a → ∃ y, φ.holds g.mem (push y (push x s)) ∧
        ∀ z, φ.holds g.mem (push z (push x s)) → z = y) →
      ∃ b : g.Domain, ∀ y, g.mem y b ↔
        ∃ x, g.mem x a ∧ φ.holds g.mem (push y (push x s)) :=
  cohen_quotient_replacement cover (ordinary_cohen_filter_is_truth_ready cover F)

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.ground_internal_witness_bound
#print axioms IU16410.CohenRealization.cohen_forcing_witness_bound
#print axioms IU16410.CohenRealization.cohen_quotient_collection_named
#print axioms IU16410.CohenRealization.cohen_quotient_collection
#print axioms IU16410.CohenRealization.cohen_quotient_replacement
#print axioms IU16410.CohenRealization.cohen_ordinary_filter_replacement
