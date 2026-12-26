import Trace922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Numerical

open JPCube.Effective (Ar Fn RealVar)
open Computable
open JPCube.Effective (fetch fetch_comp)

def untag (i : ℕ) : Option Bool := if i = 0 then none else some (i == 2)

noncomputable def condOf (n : ℕ) : Q := fun r k => untag (read n (pair r k))
noncomputable def line (n i : ℕ) : Q := fun r k => untag (read n (pair i (pair r k)))

def Masked (n : ℕ) := Good n ∧ ∀ i, read n i ≤ 2

theorem untag_tag (b : Option Bool) : untag (tag b) = b := by
  rcases b with _|(_|_) <;> rfl

theorem retag {n : ℕ} (h : Masked n) : tags (condOf n) = read n := by
  funext i
  simp only [tags,condOf,pair_unpair]
  have g := h.2 i
  interval_cases read n i <;> rfl

theorem masked_decode {n : ℕ} (h : Masked n) : Decodes n (condOf n) := by
  have v := named h.1
  refine ⟨v.1,fun r k s => ?_⟩
  unfold query cell
  rw [v.2,← retag h]
  simp [tags,eq_comm]

theorem mask_name {q : Q} (h : JPCube.Hyperarithmetic (mask q)) :
    ∃ n, Masked n ∧ condOf n = q := by
  obtain ⟨n,d,_⟩ := mask_indices h
  have a : Names n (tags q) := by
    refine ⟨d.1,fun i j => ?_⟩
    simpa [query,cell,tags,eq_comm] using d.2 i.unpair.1 i.unpair.2 j
  refine ⟨n,⟨⟨_,a⟩,?_⟩,?_⟩
  · intro i
    rw [a.value,tags]
    rcases q i.unpair.1 i.unpair.2 with _|(_|_) <;> decide
  funext r k
  simp [condOf,a.value,tags,untag_tag]

theorem bank_name {L : ℕ → Q} (h : JPCube.Hyperarithmetic (bank L)) :
    ∃ n, Masked n ∧ line n = L := by
  obtain ⟨n,g,e⟩ := mask_name (q := asQ (bank L)) (by rwa [mask_asQ])
  refine ⟨n,g,?_⟩
  funext i r k
  change condOf n i (pair r k) = _
  simp [e,asQ,bank,mask]

theorem masked_high : High Masked := by
  have a : High (fun n => Good n ∧ ∀ i j, mark true (n,i,j) → j ≤ 2) := by
    apply good_high.and
    apply High.all
    apply High.all
    exact High.imp ((mark_low true).sub ((fst.comp fst).pair ((snd.comp fst).pair snd)))
      (High.atom (Primrec.nat_le.comp Primrec.snd (Primrec.const 2)).computablePred)
  exact a.iff fun n => ⟨fun h => ⟨h.1,fun i => h.2 i _ ((digit_iff h.1 i _).mpr rfl)⟩,
    fun h => ⟨h.1,fun i j e => ((digit_iff h.1 i j).mp e) ▸ h.2 i⟩⟩

variable {α : Type} [Primcodable α] {p q : RealVar → α → ℕ}

theorem fn_le (hp : Fn p) (hq : Fn q) : Ar (fun r a => p r a ≤ q r a) :=
  (hp.pair hq).subst (Ar.le fst snd)

theorem fn_word {f : RealVar → α → X} (hf : Fn (fun r (p : α × ℕ) => f r p.1 p.2))
    {n : α → ℕ} (hn : Computable n) : Fn (fun r a => pref (f r a) (n a)) := by
  have g : Ar (fun r (p : α × S) => p.2.length = n p.1 ∧ ∀ i, i < n p.1 →
      f r p.1 i = fetch p.2 i) := by
    apply (Ar.eq (list_length.comp snd) (hn.comp fst)).conj
    apply Ar.all
    exact (Ar.lt snd (hn.comp (fst.comp fst))).imp
      ((hf.sub ((fst.comp fst).pair snd)).eq (.lift (fetch_comp.comp (snd.comp fst) snd)))
  refine g.equiv fun r a => ⟨?_,?_⟩
  · rintro ⟨e,h⟩
    apply List.ext_getElem (by rw [len,e])
    intro i _ hi
    have d := h i (hi.trans_eq e)
    simpa [pref,fetch,hi] using d
  rintro h
  change pref (f r a.1) (n a.1) = a.2 at h
  rw [← h,len]
  refine ⟨rfl,?_⟩
  intro i hi
  simp [pref,fetch,hi]

namespace Trace
variable (t : Trace)

noncomputable def cubeFail (r : RealVar) (a : ℕ × ℕ × ℕ) :=
  t.done r a.2.1 ∧ t.done r a.2.2 ∧ ∀ m, cubeCheck.check
    (spool a.1 (pref (zip (t.out r a.2.1) (t.out r a.2.2)) m) (pref (IU923.tape 0 r) m)) = true

theorem onAr : Ar t.cubeFail := by
  unfold cubeFail
  apply (t.done_ar.sub (fst.comp snd)).conj
  apply (t.done_ar.sub (snd.comp snd)).conj
  apply Ar.all
  have h : Fn (fun r (p : (ℕ × ℕ × ℕ) × ℕ) =>
      pref (zip (t.out r p.1.2.1) (t.out r p.1.2.2)) p.2) := by
    apply fn_word _ snd
    exact pair_fn (t.out_fn.sub ((fst.comp (snd.comp (fst.comp fst))).pair snd))
      (t.out_fn.sub ((snd.comp (snd.comp (fst.comp fst))).pair snd))
  have c : Primrec (fun p : ℕ × S × S => spool p.1 p.2.1 p.2.2) :=
    spool_pr Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact ((((Fn.lift (fst.comp fst)).pair (h.pair ((pref_fn 0).sub snd))).map c.to_comp).map
    cubeCheck_pr.to_comp).eq (.lift (const true))

theorem onIff {e a b : ℕ} (he : Valid e) (ha : Masked a) (hb : Good b) :
    (∃ r, t.cubeFail r (e,a,b)) ↔ ¬ onCube e (condOf a) (read b) := by
  rw [cube_reject he]
  simp only [not_forall,not_exists,Bool.not_eq_false,retag ha]
  constructor
  · rintro ⟨r,da,db,h⟩
    simp only [t.correct ha.1 da,t.correct hb db,spool_eq] at h
    exact ⟨_,h⟩
  rintro ⟨z,hz⟩
  obtain ⟨r,f,g⟩ := t.full z
  have da := t.complete g ha.1
  have db := t.complete g hb
  refine ⟨r,da,db,?_⟩
  simp only [t.correct ha.1 da,t.correct hb db,spool_eq,f]
  exact hz

end Trace
end Numerical
end IU922
