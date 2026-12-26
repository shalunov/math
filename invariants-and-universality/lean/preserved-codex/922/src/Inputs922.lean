import Coding922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open TypicalConstantSelection (Projection digitRead Cert Both cp_imp cp_ball both_all
  decodeD decodeD_encode pr_decodeD fieldRead unflat flat_unflat unflat_flat)

theorem cuts_prefix {p : K → Prop} (h : anNat p) :
    Projection (fun n _ => n) {n : ℕ | p (decodeD n)} := by
  obtain ⟨t,ht,e⟩ := h
  exact ⟨_,pre ht ((pr_decodeD.comp Primrec.fst).pair Primrec.snd),fun i => e (decodeD i)⟩

theorem law_index {μ : Measure X} (h : eff μ) :
    ∃ n, Valid n ∧ ∀ k : K, Holds n (probe (Encodable.encode k)) ↔ Brief922.cut μ k := by
  have hp : delta (fun x _ => Brief922.cut μ (decodeD (x 0))) :=
    ⟨nat_analytic (cuts_prefix h.2.1),nat_analytic (cuts_prefix h.2.2)⟩
  obtain ⟨n,hn,e⟩ := unary hp
  exact ⟨n,hn,fun k => by simpa only [probe,decodeD_encode] using e (probe (Encodable.encode k))⟩

theorem digit_cert {p : Set (ℕ × ℕ)} (h : Projection digitRead p) :
    Cert (fun x i => (i,x i) ∈ p) := by
  obtain ⟨t,ht,e⟩ := h
  have c : ComputablePred (fun a : ℕ × S × S => a.1 < a.2.1.length →
      ∀ j < a.2.1.length, t ((a.1,a.2.1.getD a.1 0),a.2.2.take j)) := by
    have l := Primrec.list_length.comp
      (show Primrec (fun a : ℕ × S × S => a.2.1) from Primrec.fst.comp Primrec.snd)
    apply cp_imp (Primrec.nat_lt.comp Primrec.fst l).computablePred
    apply cp_ball l
    have i : Primrec (fun b : (ℕ × S × S) × ℕ => b.1.1) := Primrec.fst.comp Primrec.fst
    exact pre ht ((i.pair ((Primrec.list_getD 0).comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) i)).pair
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  refine ⟨_,c,fun x i => (e _).trans (exists_congr fun z => ?_)⟩
  change (∀ j, t ((i,x i),pref z j)) ↔
    ∀ m, i < (pref x m).length → ∀ j < (pref x m).length,
      t ((i,(pref x m).getD i 0),(pref z m).take j)
  simp only [len]
  constructor
  · intro a m hi j hj
    rw [get x hi,take z hj.le]
    exact a j
  intro a j
  have hi : i < max i j + 1 := Nat.lt_succ_of_le (le_max_left i j)
  have hj : j < max i j + 1 := Nat.lt_succ_of_le (le_max_right i j)
  simpa only [get x hi,take z hj.le] using a _ hi j hj

theorem point_cert {a : X} (h : TypicalConstantSelection.Hyperarithmetic a) :
    Both (fun x (_ : Unit) => a = x) := by
  have hi : Both (fun x i => a i = x i) := ⟨digit_cert h.1,digit_cert h.2⟩
  exact (both_all (r := fun x (_ : Unit) i => a i = x i) (hi.comp Primrec.snd)).congr
    (fun _ _ => funext_iff.symm)

theorem point_delta {a : X} (h : TypicalConstantSelection.Hyperarithmetic a) :
    delta (fun _ y => a = y) := by
  have g {p : X → Prop} (hc : Cert (fun y (_ : Unit) => p y)) : an (fun _ y => p y) := by
    obtain ⟨_,ht,e⟩ := hc
    exact ⟨_,pre ht ((Primrec.const ()).pair Primrec.snd),fun _ y => e y ()⟩
  exact ⟨g (point_cert h).1,g (point_cert h).2⟩

def array (x : X) : W := fun r k => x (pair r k) == 1

theorem array_flat (w : W) : array (flat w) = w := by
  funext r k
  simp [array,flat]

theorem field_read {P : Set (W × X)} (h : Projection fieldRead P) :
    an (fun x y => (array x,y) ∈ P) := by
  obtain ⟨_,ht,e⟩ := h
  have b : Primrec (fun a : T => a.1.map (fun n => n == 1)) :=
    Primrec.list_map Primrec.fst (Primrec₂.mk (Primrec.beq.comp Primrec.snd (Primrec.const 1)))
  refine ⟨_,pre ht ((b.pair (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.snd.comp Primrec.snd)),fun x y => ?_⟩
  have g : TypicalConstantSelection.flat (array x) = fun n => x n == 1 := by
    funext i
    simp [TypicalConstantSelection.flat,array]
  simpa only [fieldRead,g,pref,TypicalConstantSelection.pref,List.map_map,
    Function.comp_def] using e (array x,y)

theorem array_index {P : Set (W × X)} (h : TypicalConstantSelection.LightfaceDelta11 P) :
    ∃ n, Valid n ∧ ∀ w y, Holds n (zip (flat w) y) ↔ (w,y) ∈ P := by
  obtain ⟨n,hn,e⟩ := field_index (P := fun x y => (array x,y) ∈ P)
    ⟨field_read h.1,field_read h.2⟩
  exact ⟨n,hn,fun w y => by simpa only [array_flat] using e (flat w) y⟩

theorem F_window (x y : W) : F x y ↔ TypicalConstantSelection.F x y := by
  constructor
  · rintro ⟨R,h⟩
    apply (Set.finite_lt_nat R).subset
    intro i hi
    change i < R
    apply lt_of_not_ge
    intro l
    obtain ⟨K,g⟩ := h i l
    exact hi ((Set.finite_lt_nat K).subset fun j hj => lt_of_not_ge (fun e => hj (g j e)))
  intro h
  obtain ⟨R,g⟩ := Set.Finite.bddAbove h
  refine ⟨R+1,fun r hr => ?_⟩
  have fin : {k | x r k ≠ y r k}.Finite := Set.not_infinite.mp fun a =>
    not_le_of_gt hr (g (show r ∈ {i | {k | x i k ≠ y i k}.Infinite} from a))
  obtain ⟨K,hK⟩ := fin.bddAbove
  exact ⟨K+1,fun k hk => Classical.byContradiction fun a => not_le_of_gt hk
    (hK (show k ∈ {j | x r j ≠ y r j} from a))⟩

end IU922
