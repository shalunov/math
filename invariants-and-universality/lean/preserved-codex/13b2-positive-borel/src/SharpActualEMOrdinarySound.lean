import SharpActualEMRealizedCollapse
import SharpRelativization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}

/-- The decoder's literal outgoing edges at a node of an ordinary
formula. The distinguished mark operation is absent at such a node. -/
structure SharpEMOrdinaryNode (G : SharpEMDecoder V) (c : V.obj)
    (el er ml mr l r b : V.obj → Prop) : Prop where
  code : V.mem c G.C
  eqL : ∀ j, V.atPair G.EL c j ↔ el j
  eqR : ∀ j, V.atPair G.ER c j ↔ er j
  memL : ∀ j, V.atPair G.ML c j ↔ ml j
  memR : ∀ j, V.atPair G.MR c j ↔ mr j
  noMark : ∀ j, ¬ V.atPair G.Mk c j
  left : ∀ j, V.atPair G.Fl c j ↔ l j
  right : ∀ j, V.atPair G.Fr c j ↔ r j
  body : ∀ j, V.atPair G.Bdy c j ↔ b j

/-- A syntax certificate only. There is no environment or truth table
in this predicate. -/
inductive SharpEMOrdinaryCode (G : SharpEMDecoder V) : Formula → V.obj → Prop where
  | eq {i j : Nat} {c : V.obj}
      (h : SharpEMOrdinaryNode G c (· = sharpTag V i) (· = sharpTag V j)
        (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) :
      SharpEMOrdinaryCode G (.eq i j) c
  | mem {i j : Nat} {c : V.obj}
      (h : SharpEMOrdinaryNode G c (fun _ => False) (fun _ => False)
        (· = sharpTag V i) (· = sharpTag V j) (fun _ => False) (fun _ => False) (fun _ => False)) :
      SharpEMOrdinaryCode G (.mem i j) c
  | bot {c : V.obj}
      (h : SharpEMOrdinaryNode G c (fun _ => False) (fun _ => False) (fun _ => False)
        (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) :
      SharpEMOrdinaryCode G .bot c
  | imp {p q : Formula} {c d e : V.obj}
      (h : SharpEMOrdinaryNode G c (fun _ => False) (fun _ => False) (fun _ => False)
        (fun _ => False) (· = d) (· = e) (fun _ => False))
      (a : SharpEMOrdinaryCode G p d) (b : SharpEMOrdinaryCode G q e) :
      SharpEMOrdinaryCode G (.imp p q) c
  | all {p : Formula} {c d : V.obj}
      (h : SharpEMOrdinaryNode G c (fun _ => False) (fun _ => False) (fun _ => False)
        (fun _ => False) (fun _ => False) (fun _ => False) (· = d))
      (a : SharpEMOrdinaryCode G p d) : SharpEMOrdinaryCode G (.all p) c

theorem sharp_actual_em_ordinary_valid {p : Formula} {c : V.obj}
    (h : SharpEMOrdinaryCode G p c) : V.mem c G.C := by
  cases h with
  | eq h | mem h | bot h | imp h _ _ | all h _ => exact h.code

private theorem emTagIn (V : ZFCModel.{0}) (i : Nat) : V.mem (sharpTag V i) V.omega := by
  induction i with
  | zero => exact V.laws.infinity.1.1
  | succ _ ih => exact V.laws.infinity.1.2 _ ih

def sharpEMLookup (V : ZFCModel.{0}) (g : V.obj) (i : Nat) := V.app g (sharpTag V i)

private theorem emLookupPush {U g b x : V.obj} (gm : V.Map g V.omega U)
    (bm : V.Map b V.omega U) (up : sharpAssignmentPush V g b x) :
    sharpEMLookup V b = push x (sharpEMLookup V g) := by
  funext i
  cases i with
  | zero => exact map_at bm up.1
  | succ j => exact map_at bm (up.2 _ _ _ (emTagIn V j) rfl (gm.2 _ (emTagIn V j)).2)

/-- Every certified ordinary code agrees with its actual row at
every internally coded assignment. -/
theorem sharp_actual_em_ordinary_sound {U A E D I S R W c : V.obj} {f : Formula}
    (J : SharpEMReads G U A E D I S R W)
    (h : SharpEMOrdinaryCode G f c) (g : V.obj) (mg : V.Map g V.omega U) :
    V.atPair S c g ↔ sharpClassSat V.mem (fun x => V.mem x U)
      (fun n => V.app g (sharpTag V n)) f := by
  change _ ↔ sharpClassSat V.mem (fun x => V.mem x U) (sharpEMLookup V g) f
  have generalization (i a : V.obj) :
      (∀ d x, V.mem d G.C → V.atPair G.Bdy i d → V.mem x U → sharpEMInst V U S d a x) ↔
       ∀ d, V.atPair G.Bdy i d → V.mem d G.C → ∀ x, V.mem x U → sharpEMInst V U S d a x :=
    ⟨fun h d e dc x => h d x dc e, fun h d x dc e => h d e dc x⟩
  induction h generalizing g with
  | @eq i j c h =>
    rw [J.step _ _ h.code mg]
    simp [sharpEMClause,sharpAtomic,h.eqL,h.eqR,h.memL,h.memR,h.noMark,h.left,h.body,
      sharpClassSat,sharpEMLookup]
    constructor
    · rintro ⟨x,l,r⟩
      exact (map_at mg l).trans (map_at mg r).symm
    · intro e
      exact ⟨_,(mg.2 _ (emTagIn V i)).2,e.symm ▸ (mg.2 _ (emTagIn V j)).2⟩
  | @mem i j c h =>
    rw [J.step _ _ h.code mg]
    simp [sharpEMClause,sharpAtomic,h.eqL,h.memL,h.memR,h.noMark,h.left,h.body,
      sharpClassSat,sharpEMLookup]
    constructor
    · rintro ⟨x,l,y,r,xy⟩
      exact (map_at mg l).symm ▸ (map_at mg r).symm ▸ xy
    · intro xy
      exact ⟨_,(mg.2 _ (emTagIn V i)).2,_,(mg.2 _ (emTagIn V j)).2,xy⟩
  | bot h =>
    rw [J.step _ _ h.code mg]
    simp [sharpEMClause,sharpAtomic,h.eqL,h.memL,h.noMark,h.left,h.body,sharpClassSat]
  | imp h a b ia ib =>
    rw [J.step _ _ h.code mg]
    simp [sharpEMClause,sharpAtomic,h.eqL,h.memL,h.noMark,h.left,h.right,h.body,
      sharpClassSat]
    have ok := imp_congr (ia g mg) (ib g mg)
    exact ⟨fun ⟨_,_,_,_,rfl,rfl,r⟩ => ok.mp r,fun r =>
      ⟨_,(sharp_actual_em_ordinary_valid a),_,(sharp_actual_em_ordinary_valid b),rfl,rfl,ok.mpr r⟩⟩
  | @all p c d h a ih =>
    rw [J.step _ _ h.code mg]
    unfold sharpEMClause
    rw [generalization]
    simp [sharpAtomic,h.eqL,h.memL,h.noMark,h.left,h.body,(sharp_actual_em_ordinary_valid a),sharpClassSat]
    constructor
    · intro yes x xu
      obtain ⟨b,bm,up,ok⟩ := yes x xu
      have r := (ih b bm).mp ok
      rwa [emLookupPush mg bm up] at r
    · intro yes x xu
      obtain ⟨b,bm,up⟩ := sharp_assignment_push_exists xu mg
      refine ⟨b,bm,up,(ih b bm).mpr ?_⟩
      rw [emLookupPush mg bm up]
      exact yes x xu

theorem sharp_actual_em_formula_slots (V : ZFCModel.{0}) (f : Formula) :
    ∃ k : Nat, ∀ (U : V.obj) (s t : Nat → V.obj), (∀ i, i < k → s i = t i) →
      (sharpClassSat V.mem (fun x => V.mem x U) s f ↔
        sharpClassSat V.mem (fun x => V.mem x U) t f) := by
  induction f with
  | eq i j | mem i j =>
    refine ⟨i+j+1,fun _ s t h => ?_⟩
    simp only [sharpClassSat,h i (by omega),h j (by omega)]
  | bot => exact ⟨0,fun _ _ _ _ => Iff.rfl⟩
  | imp _ _ ia ib =>
    obtain ⟨k,hk⟩ := ia
    obtain ⟨m,hm⟩ := ib
    exact ⟨k+m,fun U s t h => imp_congr (hk U s t (fun n _ => h n (by omega)))
      (hm U s t (fun n _ => h n (by omega)))⟩
  | all p ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k,fun U s t h => ?_⟩
    have e (x : V.obj) := hk U (push x s) (push x t) (by
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact h _ (by omega))
    exact ⟨fun yes x xu => (e x).mp (yes x xu),fun yes x xu => (e x).mpr (yes x xu)⟩

theorem sharp_actual_em_fill_slots {H : V.obj} (k : Nat) (s : Nat → V.obj) (h : ∀ n, V.mem (s n) H) :
    ∃ g, V.Map g V.omega H ∧ ∀ n, n < k → sharpEMLookup V g n = s n := by
  induction k generalizing s with
  | zero =>
    obtain ⟨a,ha⟩ := V.relate V.omega H (V.env (s 0)) (fun u => u 1 = u 2) (by int16410)
    obtain ⟨gm,_⟩ := ha.map (fun _ _ => ⟨_,h 0,rfl,fun _ _ e => e⟩)
    exact ⟨a,gm,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    obtain ⟨a,am,ag⟩ := ih (fun i => s (i+1)) (fun i => h _)
    obtain ⟨g,gm,up⟩ := sharp_assignment_push_exists (h 0) am
    refine ⟨g,gm,fun n hn => ?_⟩
    rw [emLookupPush am gm up]
    cases n with
    | zero => rfl
    | succ n => exact ag _ (by omega)

/-- A purely syntactic certificate for one ordinary formula is sufficient
to transport its entire truth relation along the realized collapse. -/
theorem sharp_actual_em_realized_certified
    {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj}
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (v : Nat → V.obj) (vh : ∀ n, V.mem (v n) H)
    {f : Formula} {c : V.obj} (cert : SharpEMOrdinaryCode G f c) :
    sharpClassSat V.mem (fun x => V.mem x U) v f ↔
    sharpClassSat V.mem (fun x => V.mem x T) (fun n => V.app F (v n)) f := by
  obtain ⟨k,read⟩ := sharp_actual_em_formula_slots V f
  obtain ⟨g,gm,gv⟩ := sharp_actual_em_fill_slots k v vh
  have gy := (q.stock _).mpr gm
  have tm := (q.new.env _).mp (q.transport.2 _ gy).1
  have tv (i : Nat) (hi : i < k) :
      sharpEMLookup V (V.app J g) i = V.app F (v i) :=
    (map_at q.map (q.slots _ gy _ _ _ (gm.2 _ (emTagIn V i)).2 (tm.2 _ (emTagIn V i)).2)).symm.trans
      (congrArg (V.app F) (gv i hi))
  exact (read U _ _ gv).symm.trans
    ((sharp_actual_em_ordinary_sound q.old cert g (sharp_em_map_widen gm q.hull.inside)).symm.trans
      ((q.truth _ _ (sharp_actual_em_ordinary_valid cert) gy).trans ((sharp_actual_em_ordinary_sound q.new cert _ tm).trans
        (read T _ (fun n => V.app F (v n)) tv))))

/-- The remaining input to all-formula transfer is syntax coverage by
the given decoder, independently of either interpretation. -/
theorem sharp_actual_em_realized_ordinary
    {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj}
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (codes : ∀ f : Formula, ∃ c, SharpEMOrdinaryCode G f c)
    (v : Nat → V.obj) (vh : ∀ n, V.mem (v n) H) (f : Formula) :
    sharpClassSat V.mem (fun x => V.mem x U) v f ↔
    sharpClassSat V.mem (fun x => V.mem x T) (fun n => V.app F (v n)) f := by
  obtain ⟨_,cert⟩ := codes f
  exact sharp_actual_em_realized_certified q v vh cert

end IU13B2.Dyadic.InternalTree.Loom
