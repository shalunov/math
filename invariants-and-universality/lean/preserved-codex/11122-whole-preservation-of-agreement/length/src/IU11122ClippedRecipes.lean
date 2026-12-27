import IU11122BoxSchedule

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {π : V.obj}

def ClippedRecipe (V : ZFCModel.{0}) (Z π d m h n p : V.obj) :=
  ∃ l r w t s q, l = V.ordered V.one (V.ordered (V.succ n) V.one) ∧
    r = V.ordered V.empty (V.ordered (V.succ n) V.one) ∧
    V.atPair d (V.succ n) w ∧ NatMul V.toSets m w t ∧ q = V.ordered V.one t ∧
    RawCharges V h p s ∧ PrefixCeiling V s q ∧
    (∀ y, V.mem y Z → OpenTest V l r y →
      ∃ i a b, V.mem i V.omega ∧ V.atPair p i (openPair V a b) ∧ OpenTest V a b y) ∧
    ∀ i z, V.atPair p i z → z ≠ openPad V → ClockSlot V π n i

theorem dClippedRecipe (V : ZFCModel.{0}) (Z π d m h n p : Nat) :
    V.D (fun z => ClippedRecipe V (z Z) (z π) (z d) (z m) (z h) (z n) (z p)) := by
  unfold ClippedRecipe openPair openPad
  repeat' first | apply dClockSlot | apply dRawCharges | apply dPrefixCeiling | apply dOpenTest | apply codeNatMul | apply D.some | apply D.every | apply D.neg | apply D.imp | apply D.both | apply D.atom | apply D.atPair | apply lifteq | apply liftatPair | apply liftatom | apply tOrdered | apply tIndex | apply tOmega | apply tEmpty | apply tOne | apply tSucc

theorem clipped_recipe_iff (dy : Dyadic V d) (mp : V.Map p V.omega J)
    (len : LengthGraph V J h) :
    ClippedRecipe V Z π d M.val h A.val p ↔
    (∃ s, Totals V h p s ∧ PrefixCeiling V s (frac 1 (M*dy.width (A+1)))) ∧
    (∀ y, V.mem y Z → OpenTest V (minusQ (A+1) 1) (plusQ (A+1) 1) y →
      ∃ i a b, V.mem i V.omega ∧ V.atPair p i (openPair V a b) ∧ OpenTest V a b y) ∧
    ∀ i, V.mem i V.omega → V.app p i ≠ openPad V → ClockSlot V π A.val i := by
  unfold ClippedRecipe
  rw [← next_val]
  constructor
  · rintro ⟨_,_,w,t,s,_,rfl,rfl,edge,mul,rfl,cs,ceil,hit,loc⟩
    have ew : (dy.width (A+1)).val = w := map_at dy.map edge
    subst w
    obtain rfl := (mul_iff (A:=M) (B:=dy.width (A+1))).mp mul
    exact ⟨⟨s,(raw_length_totals len mp).mp cs,ceil⟩,hit,
      fun _ mi => loc _ _ (mp.2 _ mi).2⟩
  rintro ⟨⟨s,cs,ceil⟩,hit,loc⟩
  exact ⟨_,_,_,_,s,_,rfl,rfl,(dy.map.2 _ (A+1).num).2,
    (mul_iff (A:=M) (B:=dy.width (A+1))).mpr rfl,rfl,(raw_length_totals len mp).mpr cs,
    ceil,hit,fun i _ edge ne => loc i (pair_domain mp edge).1 (by rw [map_at mp edge]; exact ne)⟩

theorem collect_clipped_recipes (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (sub : V.sub Z S)
    (dy : Dyadic V d) (hm : 0 < M)
    (cat : OpenCatalog V J) (len : LengthGraph V J h)
    (sch : Schedule V W π) (sp : RecipeSpace V J R)
    (mf : V.Map f V.omega c)
    (boxes : ∀ n, V.mem n V.omega → BoxBudget V S η Z d M.val n (V.app f n)) :
    ∃ P, V.Map P V.omega R ∧ ∀ n, V.mem n V.omega →
      ClippedRecipe V Z π d M.val h n (V.app P n) := by
  obtain ⟨r,rel⟩ := V.relate V.omega R (push Z (push π (push d (push M.val (V.env h)))))
    (fun z => ClippedRecipe V (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) (z 1))
    (dClippedRecipe V 5 6 7 8 9 0 1)
  change V.Rel V.omega R r (ClippedRecipe V Z π d M.val h) at rel
  apply select rel
  intro n mn
  let k : N V := ⟨n,mn⟩
  have mu := (mf.2 _ mn).1
  obtain ⟨op,sm,_,cover⟩ := (box_budget_iff (M:=M) (A:=k) law.1 mu dy).mp (boxes _ mn)
  obtain ⟨T,ct,marks⟩ := maximal_catalog S (V.app f n) (k+1).val d
  obtain ⟨a,ma,inj,slots⟩ := sch.assign mn ct
  obtain ⟨p,g,rows⟩ := cell_slots rc cat dy marks a
  change MarkRows V S c (k+1).val d T a J p g at rows
  obtain ⟨s,tot⟩ := length_totals len rows.1
  obtain ⟨apart,inside⟩ := marked_partition hs dy marks ma rows
  have ceil := marked_prefix_bound law.1 rows.2.1 apart tot (box_scale_pos (k+1))
    (times_pos hm (dy.pos (k+1))) (fun _ mi => marked_cost hs rc law dy cat len marks rows mi)
    mu inside sm
  refine ⟨_,(sp p).mpr rows.1,(clipped_recipe_iff (M:=M) (A:=k) dy rows.1 len).mpr
    ⟨⟨_,tot,ceil⟩,?_,?_⟩⟩
  · intro y my h
    exact marked_hits hs dy op (next_pos k) marks ma inj rows (sub _ my) (cover _ my h)
      (box_hit_band ((hs _).mp (sub _ my)) h)
  intro i mi ne
  rcases cell_slot_read (rows.2.2 _ mi) with ⟨_,eq,_⟩|⟨t,_,_,_,mt,edge,_⟩
  · exact (ne eq).elim
  rw [← map_at ma edge]
  exact slots t mt

end
end IU11122
