import SharpActualEMInnerStock
import SharpMarkedRootFrameMatch
import SharpMarkedHistorySyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {I : V.obj → Prop}

private def emInnerPairAt (x y k : Nat) (f : Formula) : Formula :=
  sharpRename (push x (push y (fun n => n+k))) f

private theorem emInnerPairAt_sat (s : Nat → V.obj) (x y k : Nat) (f : Formula) :
    sharpClassSat V.mem I s (emInnerPairAt x y k f) ↔
      sharpClassSat V.mem I (push (s x) (push (s y) (fun n => s (n+k)))) f := by
  have slots : s ∘ push x (push y (fun n => n+k)) =
      push (s x) (push (s y) (fun n => s (n+k))) := by
    funext n
    rcases n with _|_|n <;> rfl
  unfold emInnerPairAt
  rw [sharp_class_rename,slots]

/-- Under the row quantifiers the environment starts with a,c,W,U,X,b,i,j.
The newly bound ordered pair occupies slot zero of both truth probes. -/
private def emInnerPairRow (T : Formula) : Formula :=
  sharpFEx (sharpFAnd (sharpBOrdered 0 2 1).compile
    (sharpFIff (emInnerPairAt 0 4 9 T) (emInnerPairAt 0 3 9 T)))

private theorem emInnerPairRow_sat (z : SharpActualInnerZF V I)
    (s : Nat → V.obj) (sc : ∀ n, I (s n)) (T : Formula) :
    sharpClassSat V.mem I s (emInnerPairRow T) ↔
      (sharpClassSat V.mem I (push (V.ordered (s 1) (s 0)) (push (s 3) (fun n => s (n+8)))) T ↔
       sharpClassSat V.mem I (push (V.ordered (s 1) (s 0)) (push (s 2) (fun n => s (n+8)))) T) := by
  have pair (t : V.obj) (tc : I t) :
      sharpClassSat V.mem I (push t s) (sharpBOrdered 0 2 1).compile ↔
        t = V.ordered (s 1) (s 0) :=
    ((sharpBOrdered 0 2 1).absolute I z.transitive _ (sharp_inner_env_push sc tc)).trans
      (sharp_bordered_sat _ _ _ _)
  have oc : I (V.ordered (s 1) (s 0)) :=
    z.pair _ _ (z.pair _ _ (sc 1) (sc 1)) (z.pair _ _ (sc 1) (sc 0))
  unfold emInnerPairRow
  simp only [sharp_sat_exist_class,sharp_sat_and_class,sharp_class_iff,emInnerPairAt_sat]
  constructor
  · rintro ⟨t,tc,eq,read⟩
    obtain rfl := (pair _ tc).mp eq
    exact read
  · exact fun read => ⟨_,oc,(pair _ oc).mpr rfl,read⟩

private def emInnerPairRows (T : Formula) : Formula :=
  .all (.all (.imp (.mem 1 8) (.imp (sharpBMap 0 9 4).compile (emInnerPairRow T))))

private theorem emInnerPairRows_sat (z : SharpActualInnerZF V I)
    (s : Nat → V.obj) (sc : ∀ n, I (s n)) (T : Formula) :
    sharpClassSat V.mem I s (emInnerPairRows T) ↔
      ∀ c a, V.mem c (s 6) → I a → V.Map a (s 7) (s 2) →
        (sharpClassSat V.mem I (push (V.ordered c a) (push (s 1) (fun n => s (n+6)))) T ↔
         sharpClassSat V.mem I (push (V.ordered c a) (push (s 0) (fun n => s (n+6)))) T) := by
  let u (c a : V.obj) := push a (push c s)
  have uc {c a : V.obj} (cc : I c) (ac : I a) : ∀ n, I (u c a n) :=
    sharp_inner_env_push (sharp_inner_env_push sc cc) ac
  have map {c a : V.obj} (cc : I c) (ac : I a) :
      sharpClassSat V.mem I (u c a) (sharpBMap 0 9 4).compile ↔ V.Map a (s 7) (s 2) :=
    ((sharpBMap 0 9 4).absolute I z.transitive _ (uc cc ac)).trans (sharp_bmap_sat _ _ _ _)
  change (∀ c, I c → ∀ a, I a → V.mem c (s 6) →
    sharpClassSat V.mem I (u c a) (sharpBMap 0 9 4).compile →
    sharpClassSat V.mem I (u c a) (emInnerPairRow T)) ↔ _
  constructor
  · intro H c a hc ac am
    have cc := z.transitive _ _ (sc 6) hc
    exact (emInnerPairRow_sat z _ (uc cc ac) T).mp (H c cc a ac hc ((map cc ac).mpr am))
  · intro H c cc a ac hc hm
    exact (emInnerPairRow_sat z _ (uc cc ac) T).mpr (H c a hc ac ((map cc ac).mp hm))

/-- Free slots are b,i,j followed by the complete common parameter list.
The height probes use the three levels X,U,W and the corresponding heights.
The truth probes use the same ordered code and assignment in both levels. -/
def sharpEMInnerPairFormula (H T : Formula) : Formula :=
  sharpFEx (sharpFEx (sharpFEx (sharpFAnd (emInnerPairAt 2 3 6 H)
    (sharpFAnd (emInnerPairAt 1 4 6 H)
      (sharpFAnd (emInnerPairAt 0 5 6 H) (emInnerPairRows T))))))

theorem sharp_actual_em_inner_pair_syntax (z : SharpActualInnerZF V I)
    (v : Nat → V.obj) (vc : ∀ n, I (v n)) (omega : v 1 = V.omega)
    {b i j : V.obj} (bc : I b) (ic : I i) (jc : I j) (H T : Formula) :
    sharpClassSat V.mem I (push b (push i (push j v))) (sharpEMInnerPairFormula H T) ↔
    ∃ X U W, I X ∧ I U ∧ I W ∧
      sharpClassSat V.mem I (push X (push b v)) H ∧
      sharpClassSat V.mem I (push U (push i v)) H ∧
      sharpClassSat V.mem I (push W (push j v)) H ∧
      ∀ c a, V.mem c (v 0) → I a → V.Map a V.omega X →
        (sharpClassSat V.mem I (push (V.ordered c a) (push U v)) T ↔
         sharpClassSat V.mem I (push (V.ordered c a) (push W v)) T) := by
  let s := push b (push i (push j v))
  have sc : ∀ n, I (s n) :=
    sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push vc jc) ic) bc
  have rows {X U W : V.obj} (xc : I X) (uc : I U) (wc : I W) :
      sharpClassSat V.mem I (push W (push U (push X s))) (emInnerPairRows T) ↔
      ∀ c a, V.mem c (v 0) → I a → V.Map a V.omega X →
        (sharpClassSat V.mem I (push (V.ordered c a) (push U v)) T ↔
         sharpClassSat V.mem I (push (V.ordered c a) (push W v)) T) := by
    rw [← omega]
    exact emInnerPairRows_sat z _
      (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push sc xc) uc) wc) T
  unfold sharpEMInnerPairFormula
  simp only [sharp_sat_exist_class,sharp_sat_and_class,emInnerPairAt_sat]
  constructor
  · rintro ⟨X,xc,U,uc,W,wc,hx,hu,hw,read⟩
    exact ⟨X,U,W,xc,uc,wc,hx,hu,hw,(rows xc uc wc).mp read⟩
  · rintro ⟨X,U,W,xc,uc,wc,hx,hu,hw,read⟩
    exact ⟨X,xc,U,uc,W,wc,hx,hu,hw,(rows xc uc wc).mpr read⟩

end IU13B2.Dyadic.InternalTree.Loom
