import IU311InternalMinimalWitness

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 9800

def OrdSeq (M : Model.{u}) (I : M.obj) (n : N M) (p : M.obj) :=
  On M n.v p ∧ ∀ i, M.mem i n.v → M.mem (read M p i) I

variable {Γ : Type u} {A : Ctx M Γ}

theorem dOrdSeq {I p : Γ → M.obj} {n : Γ → N M}
    (hI : V A I) (hn : Num A n) (hp : V A p) :
    D A (fun t => OrdSeq M (I t) (n t) (p t)) :=
  (dOn hn.v hp).and (.all (((V.last A).mem hn.v.up).imp ((hp.up.rd (V.last A)).mem hI.up)))

theorem applyDef2 {R : M.obj → M.obj → Prop} (dR : D (base M).up (fun s => R s.1 s.2))
    {x y : Γ → M.obj} (hx : V A x) (hy : V A y) :
    D A (fun t => R (x t) (y t)) := by
  have r : D A.up.up (fun t => R t.1.2 t.2) := D.pull dR (B:=A.up.up) (r:=fun s => (s.1.2,s.2)) (by
    intro f h
    rcases h with rfl|⟨o,ho,rfl⟩
    · exact .inl rfl
    rcases ho with rfl | ⟨c,rfl⟩
    · exact .inr ⟨Prod.snd,.inl rfl,rfl⟩
    · exact A.up.up.param c)
  have ex : D A (fun t => ∃ i j, i = x t ∧ j = y t ∧ R i j) :=
    .ex (.ex ((((V.last A).up.eq hx.up.up)).and (((V.last A.up).eq hy.up.up).and r)))
  exact ex.congr fun t => ⟨fun ⟨i,j,e,f,h⟩ => by rwa [e,f] at h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

def extendOrd (M : Model.{u}) (m : N M) (p j : M.obj) :=
  tab M (S m).v (fun i => if i = m.v then j else read M p i)

theorem vExtendOrd {m : Γ → N M} {p j : Γ → M.obj}
    (hm : Num A m) (hp : V A p) (hj : V A j) :
    V A (fun t => extendOrd M (m t) (p t) (j t)) :=
  vTab hm.s.v (V.ite ((V.last A).eq hm.v.up) hj.up (hp.up.rd (V.last A)))

theorem extendOrd_spec (m : N M) (p j : M.obj) :
    On M (S m).v (extendOrd M m p j) ∧
      ∀ i, M.mem i (S m).v → read M (extendOrd M m p j) i = if i = m.v then j else read M p i :=
  tab_spec _ (V.ite ((V.root M).eq (V.const m.v)) (V.const j) ((V.const p).rd (V.root M)))

theorem extendOrd_correct {I p j : M.obj} {m : N M} (hp : OrdSeq M I m p) (hj : M.mem j I) :
    OrdSeq M I (S m) (extendOrd M m p j) ∧ M.sub p (extendOrd M m p j) := by
  have e := extendOrd_spec m p j
  refine ⟨⟨e.1,fun i hi => ?_⟩,fun z hz => ?_⟩
  · rw [e.2 _ hi]
    rcases (mem_succ _ _).mp hi with a|rfl
    · rw [ite_eq_right (show i ≠ m.v from fun h => no_self M m.v (h ▸ a))]
      exact hp.2 _ a
    · rw [ite_eq_left rfl]
      exact hj
  · obtain ⟨i,hi,rfl⟩ := (hp.1 _).mp hz
    have full := (mem_succ _ _).mpr (.inl hi)
    exact (e.1 _).mpr ⟨i,full,by
      rw [e.2 _ full,ite_eq_right (show i ≠ m.v from fun h => no_self M m.v (h ▸ hi))]⟩

theorem extendOrd_sub {I p q : M.obj} {m n : N M} (hp : OrdSeq M I m p) (hq : OrdSeq M I n q)
    (pq : M.sub p q) (less : m < n) :
    M.sub (extendOrd M m p (read M q m.v)) q := by
  have e := extendOrd_spec m p (read M q m.v)
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (e.1 _).mp hz
  rw [e.2 _ hi]
  rcases (mem_succ _ _).mp hi with a | rfl
  · rw [ite_eq_right (show i ≠ m.v from fun h => no_self M m.v (h ▸ a))]
    exact pq _ ((hp.1 _).mpr ⟨i,a,rfl⟩)
  · rw [ite_eq_left rfl]
    exact (hq.1 _).mpr ⟨m.v,less,rfl⟩

theorem ord_seq_ext {I p q : M.obj} {n : N M} (hp : OrdSeq M I n p) (hq : OrdSeq M I n q)
    (pq : M.sub p q) : p = q := by
  apply On.ext hp.1 hq.1
  intro i hi
  exact (read_on hq.1 (pq _ ((hp.1 _).mpr ⟨i,hi,rfl⟩))).symm

theorem empty_ord_seq (I : M.obj) : OrdSeq M I 0 M.empty :=
  ⟨fun x => ⟨fun h => (M.empty_spec _ h).elim,by rintro ⟨i,h,_⟩; exact (M.empty_spec i h).elim⟩,
    fun i h => (M.empty_spec i h).elim⟩

/-- AD union of an arbitrary internally finite list of selections
from an arbitrary ordinal, without requiring that the whole array
of finite choices was externally enumerated or already well ordered. -/
theorem finite_ordinal_sequences_residual {I d f : M.obj} (ad : AD M)
    (fi : Injects M d f) (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (hI : M.Ordinal I) (n : N M) (R : M.obj → M.obj → Prop)
    (dR : D (base M).up (fun t => R t.1 t.2))
    (each : ∀ p, OrdSeq M I n p → Residual M d M.empty (R p)) :
    Residual M d M.empty (fun x => ∀ p, OrdSeq M I n p → R p x) := by
  let Q (p x : M.obj) := ∀ q, OrdSeq M I n q → M.sub p q → R q x
  have DQ {Ξ : Type u} {B : Ctx M Ξ} {p x : Ξ → M.obj} (hp : V B p) (hx : V B x) :
      D B (fun t => Q (p t) (x t)) := by
    unfold Q
    apply D.all
    let q := V.last B
    exact (dOrdSeq (V.const I) (Num.const n) q).imp ((dSub hp.up q).imp (applyDef2 dR q hx.up))
  let Goal (k : N M) := ∀ (m : N M) (p : M.obj), plus m k = n →
    OrdSeq M I m p → Residual M d M.empty (Q p)
  have dGoal : D (base M) (fun k => Goal (asN M k)) := by
    unfold Goal
    apply D.allN
    apply D.all
    let m := (Num.norm (V.last (base M))).up
    let k := (Num.norm (V.root M)).up.up
    let p := V.last (base M).up
    apply D.imp ((m.add k).eq (Num.const n))
    apply D.imp (dOrdSeq (V.const I) m p)
    apply dResidual (V.const d) (V.const _)
    exact DQ p.up (V.last (base M).up.up)
  have g (k : N M) : Goal k := by
    apply D.ind (r:=Goal) dGoal _ _ k
    · intro m p eq seq
      rw [p0] at eq
      subst m
      exact (each p seq).mono fun x _ h q qseq sub => by rwa [← ord_seq_ext seq qseq sub]
    · intro k ih m p eq seq
      have advance : plus (S m) k = n := by
        -- The two codes spell the same finite length.
        exact (IU823FO.sp m k).trans ((ps m k).symm.trans eq)
      let Bad (j : M.obj) := cut M (Boards M d) (fun x => ¬ Q (extendOrd M m p j) x)
      have E : V (base M) Bad := vCut (V.const _)
        (DQ (vExtendOrd (Num.const m) (V.const p) (V.root M).up) (V.last (base M))).neg
      have r (j) (hj : M.mem j I) : Residual M d M.empty (fun x => ¬ M.mem x (Bad j)) :=
        (ih (S m) (extendOrd M m p j) advance (extendOrd_correct seq hj).1).mono fun x hx yes bad =>
          ((mem_cut _ (DQ (vExtendOrd (Num.const m) (V.const p) (V.const j)) (V.root M)).neg _).mp bad).2 yes
      have joint := unite_intrinsic hI (internal_Unite ad fi toN) Bad E r
      refine joint.mono fun x hx pass q hq pq => ?_
      have lt : m < n := Sle.mp (advance ▸ leP (S m) k)
      let j := read M q m.v
      have ji := hq.2 _ lt
      have keep : M.sub (extendOrd M m p j) q := extendOrd_sub seq hq pq lt
      have yes : Q (extendOrd M m p j) x := by
        apply Classical.byContradiction
        intro no
        apply pass j ji
        exact (mem_cut _ (DQ (vExtendOrd (Num.const m) (V.const p) (V.const j)) (V.root M)).neg _).mpr
          ⟨(mem_boards _ _).mpr hx.1,no⟩
      exact yes q hq keep
  have eq : plus 0 n = n := zp n
  exact (g n 0 M.empty eq (empty_ord_seq I)).mono fun x _ h p hp => h p hp (empty_sub _)

end IU311Internal

#print axioms IU311Internal.finite_ordinal_sequences_residual
