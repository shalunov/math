import Realize922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open JP491EffectiveSeparation (TreeOK projSet word separatorCode separatorCode_computable
  separator_spec separator_wf)
open TypicalConstantSelection (cp_ball ptake pref_eq)

def dword (a : S) : List Bool := (List.range a.length).map fun i =>
  a.getD (left i) 0 == right i

theorem dword_pr : Primrec dword :=
  Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
    (Primrec₂.mk (Primrec.beq.comp
      ((Primrec.list_getD 0).comp Primrec.fst (pl.comp Primrec.snd)) (pr.comp Primrec.snd)))

theorem dword_eq (y : X) (m : ℕ) : dword (pref y m) = word (digits y) m := by
  rw [dword,len]
  refine List.map_congr_left fun i hi => ?_
  simp only [digits,left,get _ ((unpair_left_le i).trans_lt (List.mem_range.mp hi))]

theorem digits_inj : Function.Injective digits := by
  intro x y h
  funext i
  have g := congrFun h (pair i (y i))
  simpa [digits,left,right] using g

def throughTest (t : T → Prop) (p : List Bool × S) :=
  p.1 = dword (p.2.map left) ∧ t (p.2.map left,p.2.map left,p.2.map right)

def treeTest (t : T → Prop) (p : List Bool × S) :=
  ∀ m < p.1.length + 1, throughTest t (p.1.take m,p.2.take m)

open Classical in
noncomputable def treeB (t : T → Prop) : JP491EffectiveSeparation.Test :=
  fun p => decide (treeTest t p)

theorem treeB_comp {t : T → Prop} (h : ComputablePred t) : Computable (treeB t) := by
  classical
  have l : Primrec (fun p : List Bool × S => p.2.map left) :=
    Primrec.list_map Primrec.snd (Primrec₂.mk (pl.comp Primrec.snd))
  have r : Primrec (fun p : List Bool × S => p.2.map right) :=
    Primrec.list_map Primrec.snd (Primrec₂.mk (pr.comp Primrec.snd))
  have c : ComputablePred (throughTest t) :=
    conj (Primrec.eq.comp Primrec.fst (dword_pr.comp l)).computablePred (pre h (l.pair (l.pair r)))
  have cp : ComputablePred (treeTest t) := by
    apply cp_ball (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst))
    exact pre c ((Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  exact cp.decide

theorem treeB_true (t : T → Prop) (p : List Bool × S) : treeB t p = true ↔ treeTest t p := by
  classical
  exact decide_eq_true_iff

theorem treeB_ok (t : T → Prop) : TreeOK (treeB t) := by
  intro u v _ he k hk
  simp only [treeB_true,treeTest] at he ⊢
  intro m hm
  rw [List.length_take,min_eq_left hk] at hm
  have l := Nat.le_of_lt_succ hm
  simpa only [List.take_take,min_eq_left l] using he m (lt_succ_of_le (l.trans hk))

theorem treeB_spec {t : T → Prop} {P : X → Prop}
    (h : ∀ y, P y ↔ ∃ z, ∀ n, t (triple y y z n)) (x : JPCube.Cantor) :
    x ∈ projSet (treeB t) ↔ ∃ y, digits y = x ∧ P y := by
  have aux (w : X) (m : ℕ) :
      throughTest t (word x m,word w m) ↔
        word x m = word (digits (left ∘ w)) m ∧
        t (triple (left ∘ w) (left ∘ w) (right ∘ w) m) := by
    have e (f : ℕ → ℕ) : (word w m).map f = pref (f ∘ w) m := by simp [word,pref]
    simp only [throughTest,e,dword_eq,triple]
  constructor
  · rintro ⟨w,hw⟩
    have a (m : ℕ) := (aux w m).mp (by
      have q := hw m
      simp only [treeB_true,treeTest] at q
      simpa [word,← List.map_take, List.take_range] using q m (by simp [word]))
    refine ⟨left ∘ w,?_,(h _).mpr ⟨right ∘ w,fun m => (a m).2⟩⟩
    funext i
    exact (pref_eq.mp (a (i+1)).1 i (Nat.lt_succ_self _)).symm
  · rintro ⟨y,rfl,hp⟩
    obtain ⟨z,hz⟩ := (h y).mp hp
    let w : X := fun i => pair (y i) (z i)
    have el : left ∘ w = y := by funext i; simp [w,left]
    have er : right ∘ w = z := by funext i; simp [w,right]
    refine ⟨w,fun n => ?_⟩
    simp only [treeB_true,treeTest]
    intro m hm
    have e : m ≤ n := Nat.le_of_lt_succ (by simpa [word] using hm)
    change throughTest t ((TypicalConstantSelection.pref (digits y) n).take m,
      (TypicalConstantSelection.pref w n).take m)
    rw [ptake _ e,ptake _ e]
    exact (aux w m).mpr (by rw [el,er]; exact ⟨rfl,hz m⟩)

theorem unary {P : X → Prop} (h : delta (fun x _ => P x)) :
    ∃ n, Valid n ∧ ∀ y, Holds n y ↔ P y := by
  obtain ⟨⟨t,ht,et⟩,⟨s,hs,es⟩⟩ := h
  have pos := treeB_spec (t := t) (P := P) (fun y => et y y)
  have neg := treeB_spec (t := s) (P := fun y => ¬P y) (fun y => es y y)
  have hd : Disjoint (projSet (treeB t)) (projSet (treeB s)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,rfl,ha⟩ := (pos _).mp hx
    obtain ⟨b,e,hb⟩ := (neg _).mp hy
    exact hb (digits_inj e ▸ ha)
  obtain ⟨n,hn,hv⟩ := realize
    (separatorCode_computable _ _ (treeB_comp ht) (treeB_comp hs))
    (separator_wf _ _ (treeB_ok t) (treeB_ok s) hd)
  obtain ⟨hp,hm⟩ := separator_spec _ _ (treeB_ok t) (treeB_ok s) hd
  refine ⟨n,hn,fun y => (hv y).trans ⟨?_,fun hy => hp ((pos _).mpr ⟨y,rfl,hy⟩)⟩⟩
  intro hy
  by_contra g
  exact Set.disjoint_left.mp hm hy ((neg _).mpr ⟨y,rfl,g⟩)

def zip (x y : X) : X := fun i => pair (x i) (y i)

theorem read_pair {P : X → X → Prop} (h : an P) :
    an (fun u _ => P (left ∘ u) (right ∘ u)) := by
  obtain ⟨t,ht,et⟩ := h
  have r {g : ℕ → ℕ} (hg : Primrec g) : Primrec (fun a : T => a.1.map g) :=
    Primrec.list_map Primrec.fst (Primrec₂.mk (hg.comp Primrec.snd))
  refine ⟨_,pre ht ((r pl).pair ((r pr).pair (Primrec.snd.comp Primrec.snd))),fun u _ => ?_⟩
  simpa only [pref,List.map_map] using et (left ∘ u) (right ∘ u)

theorem field_index {P : X → X → Prop} (h : delta P) :
    ∃ n, Valid n ∧ ∀ x y, Holds n (zip x y) ↔ P x y := by
  obtain ⟨n,hn,e⟩ := unary (P := fun u => P (left ∘ u) (right ∘ u))
    ⟨read_pair h.1,read_pair h.2⟩
  refine ⟨n,hn,fun x y => ?_⟩
  have l : left ∘ zip x y = x := by funext i; simp [zip,left]
  have r : right ∘ zip x y = y := by funext i; simp [zip,right]
  simpa only [l,r] using e (zip x y)

end IU922
