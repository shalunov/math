import IU4101FusionTrace

open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101DenseMixed
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedShapeCode
open IU4101MatchingCertificate IU4101TypedGuardTests IU4101SignedBasis IU4101FiniteBasis
open IU4101CoreRequestSequence IU4101ActualRankQueries IU4101NumericBorel IU4102.Native Classical
noncomputable section
namespace IU4101Fusion
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000

variable (e : Context M) {d : M.obj}

theorem step_pre (loc : Local e) (hd : M.mem d e.P.X) (i : N M) :
    Pre (matchesAt e d i) (matchesAt e d (S i)) :=
  (stages e loc hd i).1.1.1

theorem persistent (loc : Local e) (hd : M.mem d e.P.X) {i j p q : N M}
    (ij : i ≤ j) (m : Meets (matchesAt e d i) p q) : Meets (matchesAt e d j) p q :=
  meets_mono (chain_pre (inside_matches e d) (step_pre e loc hd) ij) m

theorem coherence (loc : Local e) (hd : M.mem d e.P.X) {p q u v : N M}
    (h : UnionMatch (matchesAt e d) p q) (g : UnionMatch (matchesAt e d) u v) :
    (p = u ↔ q = v) ∧
      (Parent e.P.a e.L e.W e.P.I p u ↔ Parent e.P.a e.L e.W e.P.I q v) := by
  obtain ⟨n,a⟩ := h
  obtain ⟨m,b⟩ := g
  have same (k : N M) (nk : S n ≤ S k) (mk : S m ≤ S k) :
      (p = u ↔ q = v) ∧
        (Parent e.P.a e.L e.W e.P.I p u ↔ Parent e.P.a e.L e.W e.P.I q v) := by
    have cl := (stages e loc hd k).1.1.2.2.1.1
    have x := persistent e loc hd nk a
    have y := persistent e loc hd mk b
    exact ⟨cl.1 p q u v x y,cl.2.2 p q u v x y⟩
  rcases IU823FO.total n m with l|l
  · exact same m (monoS l) (IU823FO.refl _)
  · exact same n (IU823FO.refl _) (monoS (le_of_lt l))

theorem rank_match (loc : Local e) (hd : M.mem d e.P.X) {p q : N M}
    (h : UnionMatch (matchesAt e d) p q) : lo p = lo q := by
  obtain ⟨n,a⟩ := h
  exact (stages e loc hd n).1.1.2.2.1.1.2.1 p q a

theorem forward (loc : Local e) (hd : M.mem d e.P.X) {p : N M} (a : active e.P (lo p)) :
    ∃ q, UnionMatch (matchesAt e d) p q := by
  have h := (stages e loc hd (forthAt p)).1.1.2.2.2.2.1
  simp only [Forth,forthAt,hi_cp,lo_cp,nz,ne_eq,not_false_eq_true,true_and] at h
  obtain ⟨q,m⟩ := h (by simp) a
  exact ⟨q,forthAt p,m⟩

theorem backward (loc : Local e) (hd : M.mem d e.P.X) {q : N M} (a : active e.P (lo q)) :
    ∃ p, UnionMatch (matchesAt e d) p q := by
  have h := (stages e loc hd (backAt q)).1.1.2.2.2.2.2.1
  have time : Back (backAt q) := by simp [Back,backAt,nz]
  have g := h time
  simp only [backAt,hi_cp] at g
  obtain ⟨p,m⟩ := g a
  exact ⟨p,backAt q,m⟩

/-- Restrict the numerical union to the unique code of the actual
rank. No preservation assertion about spurious unused codes is needed. -/
def Slot (d i : M.obj) (k l : N M) :=
  UnionMatch (matchesAt e d) (cp (rankIndex e.P i) k) (cp (rankIndex e.P i) l)

theorem slot_code {d i : Γ → M.obj} {k l : Γ → N M}
    (dd : V A d) (di : V A i) (dk : Num A k) (dl : Num A l) :
    D A (fun t => Slot e (d t) (i t) (k t) (l t)) := by
  apply D.exN
  let a := rank_index_code e.P di.up
  exact meets_code (run_code e dd.up (Num.norm (V.last A)).s).lo (a.cp dk.up) (a.cp dl.up)

theorem slot_unique (loc : Local e) (hd : M.mem d e.P.X) {i : M.obj} {k l m n : N M}
    (a : Slot e d i k l) (b : Slot e d i m n) : k = m ↔ l = n := by
  have h := (coherence e loc hd a b).1
  exact ⟨fun t => (cp_inj (h.mp (congrArg _ t))).2,fun t => (cp_inj (h.mpr (congrArg _ t))).2⟩

theorem slot_total (loc : Local e) (hd : M.mem d e.P.X) {i : M.obj} (ia : M.mem i e.P.a)
    (k : N M) : ∃ l, Slot e d i k l := by
  let r := rankIndex e.P i
  have a : active e.P (lo (cp r k)) := by rw [lo_cp]; exact (rank_index_actual ia).2
  obtain ⟨q,h⟩ := forward e loc hd a
  have nq : r = lo q := (lo_cp _ _).symm.trans (rank_match e loc hd h)
  have t : cp r (hi q) = q := by rw [nq,pair_split]
  exact ⟨hi q,show UnionMatch (matchesAt e d) (cp r k) (cp r (hi q)) from t.symm ▸ h⟩

theorem slot_onto (loc : Local e) (hd : M.mem d e.P.X) {i : M.obj} (ia : M.mem i e.P.a)
    (l : N M) : ∃ k, Slot e d i k l := by
  let r := rankIndex e.P i
  have a : active e.P (lo (cp r l)) := by rw [lo_cp]; exact (rank_index_actual ia).2
  obtain ⟨p,h⟩ := backward e loc hd a
  have np : r = lo p := (lo_cp _ _).symm.trans (rank_match e loc hd h).symm
  have t : cp r (hi p) = p := by rw [np,pair_split]
  exact ⟨hi p,show UnionMatch (matchesAt e d) (cp r (hi p)) (cp r l) from t.symm ▸ h⟩

def outSlot (d i k : M.obj) := pick 0 (Slot e d i (asN M k))
def perm (d i : M.obj) := graphSet M.omega (fun k => (outSlot e d i k).v)
def action (d : M.obj) := graphSet e.P.a (perm e d)

theorem out_slot_code {d i k : Γ → M.obj} (dd : V A d) (di : V A i) (dk : V A k) :
    Num A (fun t => outSlot e (d t) (i t) (k t)) :=
  Num.pick (slot_code e dd.up di.up (Num.norm dk.up) (Num.norm (V.last A)))

theorem perm_code {d i : Γ → M.obj} (dd : V A d) (di : V A i) :
    V A (fun t => perm e (d t) (i t)) :=
  graphSet_code (V.const M.omega) (out_slot_code e dd.up di.up (V.last A)).v

theorem action_code {d : Γ → M.obj} (dd : V A d) :
    V A (fun t => action e (d t)) :=
  graphSet_code (V.const e.P.a) (perm_code e dd.up (V.last A))

theorem perm_spec (loc : Local e) (hd : M.mem d e.P.X) {i : M.obj} (ia : M.mem i e.P.a) :
    SlotPermutation M.omega (perm e d i) ∧
    ∀ k l : N M, IU4102.val (perm e d i) k.v l.v ↔ Slot e d i k l := by
  obtain ⟨g,read⟩ := built_graph M.omega (P:=IU4102.el M.omega)
    (out_slot_code e (V.const d) (V.const i) (V.root M)).v (fun k _ => (outSlot e d i k).ok)
  have val (k l : N M) : IU4102.val (perm e d i) k.v l.v ↔ Slot e d i k l := by
    obtain ⟨a,h⟩ := slot_total e loc hd ia k
    have eq : outSlot e d i k.v = a := by
      unfold outSlot
      rw [asN_v]
      exact pick_spec h (fun _ f => (slot_unique e loc hd f h).mp rfl)
    refine (read k.v l.v).trans ⟨fun b => ?_,fun b => ⟨k.ok,?_⟩⟩
    · have le : l = a := (N.ext b.2).trans eq
      exact le.symm ▸ h
    · exact congrArg N.v (((slot_unique e loc hd b h).mp rfl).trans eq.symm)
  refine ⟨⟨g,?_,?_⟩,val⟩
  · intro k m l h g'
    let u : N M := ⟨k,(IU4103.typed g h).1⟩
    let v : N M := ⟨m,(IU4103.typed g g').1⟩
    let w : N M := ⟨l,(IU4103.typed g h).2⟩
    exact congrArg N.v ((slot_unique e loc hd ((val u w).mp h) ((val v w).mp g')).mpr rfl)
  · intro l hl
    let v : N M := ⟨l,hl⟩
    obtain ⟨k,m⟩ := slot_onto e loc hd ia v
    exact ⟨k.v,(val k v).mpr m⟩

theorem action_spec (loc : Local e) (hd : M.mem d e.P.X) :
    TreeAction M.omega e.P.a e.L e.W (action e d) ∧
    ∀ n, Completes e.P.a e.P.I (action e d) (matchesAt e d (S n)) := by
  obtain ⟨g,get⟩ := built_graph e.P.a (perm_code e (V.const d) (V.root M))
    (fun _ h => (perm_spec e loc hd h).1)
  have sb : SlotBank M.omega e.P.a (action e d) := ⟨g⟩
  have read (i : M.obj) (ia : M.mem i e.P.a) (k l : N M) :
      IU4102.rel (action e d) i k.v l.v ↔ Slot e d i k l := by
    constructor
    · rintro ⟨f,h,z⟩
      obtain ⟨_,rfl⟩ := (get _ _).mp h
      exact ((perm_spec e loc hd ia).2 k l).mp z
    · exact fun z => ⟨perm e d i,(get _ _).mpr ⟨ia,rfl⟩,((perm_spec e loc hd ia).2 k l).mpr z⟩
  refine ⟨⟨sb,?_⟩,?_⟩
  · intro i j k l m n h q
    obtain ⟨ia,kw,lw⟩ := sb.types h
    obtain ⟨ja,mw,nw⟩ := sb.types q
    have s := (coherence e loc hd ((read i ia ⟨k,kw⟩ ⟨l,lw⟩).mp h)
      ((read j ja ⟨m,mw⟩ ⟨n,nw⟩).mp q)).2
    simpa only [Parent,lo_cp,hi_cp,(rank_index_actual (P:=e.P) ia).1,
      (rank_index_actual (P:=e.P) ja).1] using s
  · intro n p q h i ia ir
    apply (read i ia (hi p) (hi q)).mpr
    have r := rank_match e loc hd (p:=p) (q:=q) ⟨n,h⟩
    unfold Slot
    rw [rank_index_read (P:=e.P) ir,pair_split,r,pair_split]
    exact ⟨n,h⟩

end IU4101Fusion
