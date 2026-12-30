import SharpActualEMCrossLevelStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
namespace EMCrossSyntax

/-- Substitute ordinary formulas that uniquely name each input. The outer
model, carrier, and parameter occur only in the correctness theorem. -/
def slot (j : Nat) := Formula.eq 0 (j+1)
def lift (p : Formula) := sharpRename (push 0 (fun i => i+2)) p
def constTerm (k : Nat) (p : Formula) := sharpRename (push 0 (fun _ => k+1)) p
def atomic (p q test : Formula) := emEx (emAnd p (emEx (emAnd (lift q) test)))
def substTerms : Formula → (Nat → Formula) → Formula
  | .eq i j, t => atomic (t i) (t j) (.eq 1 0)
  | .mem i j, t => atomic (t i) (t j) (.mem 1 0)
  | .bot, _ => .bot
  | .imp p q, t => .imp (substTerms p t) (substTerms q t)
  | .all p, t => .all (substTerms p (push (slot 0) (fun i => lift (t i))))

def Name (V : ZFCModel.{0}) (U A y : V.obj) (p : Formula) :=
  V.mem y U ∧ ∀ z, V.mem z U →
    (sharpClassSat V.mem (fun b => V.mem b U) (push z (V.env A)) p ↔ z = y)
def Term (V : ZFCModel.{0}) (U A : V.obj) (k : Nat)
    (f : (Nat → V.obj) → V.obj) (p : Formula) :=
  ∀ s : Nat → V.obj, (∀ i, V.mem (s i) U) → s k = A → V.mem (f s) U ∧
    ∀ z, V.mem z U →
      (sharpClassSat V.mem (fun b => V.mem b U) (push z s) p ↔ z = f s)

variable {V : ZFCModel.{0}} {U A y : V.obj} {p q : Formula}
  {k : Nat} {f g : (Nat → V.obj) → V.obj}

theorem term_slot (V : ZFCModel.{0}) (U A : V.obj) (k j : Nat) :
    Term V U A k (fun s => s j) (slot j) :=
  fun _ hs _ => ⟨hs j,fun _ _ => Iff.rfl⟩

theorem Name.term (hy : Name V U A y p) (k : Nat) :
    Term V U A k (fun _ => y) (constTerm k p) := by
  refine fun s _ sk => ⟨hy.1,?_⟩
  intro z zu
  have e : push z s ∘ push 0 (fun _ => k+1) = push z (V.env A) := by
    funext n
    cases n with
    | zero => rfl
    | succ i => exact sk
  rw [constTerm,sharp_actual_em_rename_sat,e]
  exact hy.2 z zu

theorem Term.shift (hf : Term V U A k f p) :
    Term V U A (k+1) (fun s => f (s ∘ Nat.succ)) (lift p) := by
  intro s hs sk
  obtain ⟨fu,h⟩ := hf (s ∘ Nat.succ) (fun i => hs _) sk
  refine ⟨fu,?_⟩
  intro z zu
  have e : push z s ∘ push 0 (fun i => i+2) = push z (s ∘ Nat.succ) := by
    funext n
    cases n <;> rfl
  rw [lift,sharp_actual_em_rename_sat,e]
  exact h z zu

theorem Term.atom (hf : Term V U A k f p) (hg : Term V U A k g q) (a : Formula) :
    ∀ s : Nat → V.obj, (∀ i, V.mem (s i) U) → s k = A →
      (sharpClassSat V.mem (fun b => V.mem b U) s (atomic p q a) ↔
        sharpClassSat V.mem (fun b => V.mem b U) (push (g s) (push (f s) s)) a) := by
  intro s hs sk
  obtain ⟨fu,fp⟩ := hf s hs sk
  have fs (i : Nat) : V.mem (push (f s) s i) U := by
    cases i with
    | zero => exact fu
    | succ i => exact hs i
  obtain ⟨gu,gq⟩ := hg.shift _ fs sk
  exact (sharp_actual_em_selector_probe V.mem _ s p (f s) fu ((fp _ fu).mpr rfl)
    (fun z zu => (fp z zu).mp) _).trans
      (sharp_actual_em_selector_probe V.mem _ _ (lift q) (g s) gu ((gq _ gu).mpr rfl)
        (fun z zu => (gq z zu).mp) a)

theorem subst_sat (φ : Formula) (k : Nat)
    (t : Nat → (Nat → V.obj) → V.obj) (r : Nat → Formula) (h : ∀ n, Term V U A k (t n) (r n)) :
    ∀ s : Nat → V.obj, (∀ i, V.mem (s i) U) → s k = A →
      (sharpClassSat V.mem (fun b => V.mem b U) s (substTerms φ r) ↔
        sharpClassSat V.mem (fun b => V.mem b U) (fun i => t i s) φ) := by
  induction φ generalizing k t r with
  | eq i j => exact (h i).atom (h j) (.eq 1 0)
  | mem i j => exact (h i).atom (h j) (.mem 1 0)
  | bot => exact fun _ _ _ => Iff.rfl
  | imp _ _ ip iq =>
    exact fun s hs sk => imp_congr (ip k t r h s hs sk) (iq k t r h s hs sk)
  | all a ih =>
    let u := push (fun s : Nat → V.obj => s 0) (fun n s => t n (s ∘ Nat.succ))
    let l := push (slot 0) (fun i => lift (r i))
    have names (n : Nat) : Term V U A (k+1) (u n) (l n) := by
      cases n with
      | zero => exact term_slot V U A _ _
      | succ i => exact (h i).shift
    intro s hs sk
    have test (z : V.obj) (zu : V.mem z U) :
        sharpClassSat V.mem (fun b => V.mem b U) (push z s) (substTerms a l) ↔
        sharpClassSat V.mem (fun b => V.mem b U) (push z (fun i => t i s)) a := by
      have e : (fun i => u i (push z s)) = push z (fun i => t i s) := by
        funext i
        cases i <;> rfl
      rw [← e]
      apply ih _ u l names _ _ sk
      intro i
      cases i with
      | zero => exact zu
      | succ i => exact hs i
    exact ⟨fun b z zu => (test _ zu).mp (b z zu),fun b z zu => (test _ zu).mpr (b z zu)⟩

def subOne (φ : Formula) (r : Nat → Formula) :=
  substTerms φ (push (slot 0) (fun i => constTerm 1 (r i)))

theorem subOne_sat {v : Nat → V.obj} (au : V.mem A U) (φ : Formula) (r : Nat → Formula)
    (names : ∀ n, Name V U A (v n) (r n)) :
    ∀ z, V.mem z U →
      (sharpClassSat V.mem (fun b => V.mem b U) (push z (V.env A)) (subOne φ r) ↔
        sharpClassSat V.mem (fun b => V.mem b U) (push z v) φ) := by
  let t := push (fun s : Nat → V.obj => s 0) (fun i _ => v i)
  have ht (n : Nat) : Term V U A 1 (t n) (push (slot 0) (fun i => constTerm 1 (r i)) n) := by
    cases n with
    | zero => exact term_slot V U A _ _
    | succ i => exact (names i).term _
  intro z zu
  have e : (fun n => t n (push z (V.env A))) = push z v := by
    funext i
    cases i <;> rfl
  rw [← e]
  apply subst_sat φ 1 t _ ht _ _ rfl
  intro i
  cases i with
  | zero => exact zu
  | succ i => exact au

def byMembers (φ : Formula) (r : Nat → Formula) :=
  let a := lift (subOne φ r)
  Formula.all (sharpFAnd (.imp (.mem 0 1) a) (.imp a (.mem 0 1)))

theorem Name.of_members {v : Nat → V.obj} {r : Nat → Formula}
    (tr : V.isTrans U) (au : V.mem A U) (cover : V.mem y U) (names : ∀ n, Name V U A (v n) (r n))
    (φ : Formula) (defn : ∀ z, V.mem z U →
      (sharpClassSat V.mem (fun b => V.mem b U) (push z v) φ ↔ V.mem z y)) :
    Name V U A y (byMembers φ r) := by
  let a := lift (subOne φ r)
  refine ⟨cover,?_⟩
  intro t tu
  have read (z) (zu : V.mem z U) :
      sharpClassSat V.mem (fun b => V.mem b U) (push z (push t (V.env A)))
        (sharpFAnd (.imp (.mem 0 1) a) (.imp a (.mem 0 1))) ↔ (V.mem z t ↔ V.mem z y) := by
    have eq : push z (push t (V.env A)) ∘ push 0 (fun i => i+2) = push z (V.env A) := by
      funext i
      cases i <;> rfl
    have test : sharpClassSat V.mem (fun b => V.mem b U) (push z (push t (V.env A))) a ↔
        V.mem z y := by
      unfold a lift
      rw [sharp_actual_em_rename_sat,eq,subOne_sat au φ r names z zu,defn z zu]
    rw [sharp_sat_and_class]
    exact ((and_congr (imp_congr Iff.rfl test) (imp_congr test Iff.rfl))).trans
      ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
  constructor
  · intro h
    have rel (z) (zu : V.mem z U) := (read _ zu).mp (h z zu)
    exact V.laws.ext _ _ fun z => ⟨fun zt => (rel z (tr _ tu _ zt)).mp zt,
      fun zy => (rel z (tr _ cover _ zy)).mpr zy⟩
  rintro rfl z zu
  exact (read _ zu).mpr Iff.rfl

end EMCrossSyntax
end IU13B2.Dyadic.InternalTree.Loom
