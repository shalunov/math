import IU13B1Elementary
import Mathlib.Logic.Function.Basic

/-! From the internal paired formula algebra to first-order tests.
An assignment is a ground map on an internal finite ordinal. Only its
entries at coordinates in the given arity are constrained. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel
universe u

namespace Emb
variable {M : ZFCModel.{u}} {n X Y U V j s t D E : M.obj}

def num (M : ZFCModel.{u}) : Nat → M.obj
  | 0 => M.empty
  | i+1 => M.succ (num M i)

theorem num_mem (M : ZFCModel.{u}) (i : Nat) : M.mem (num M i) M.omega := by
  induction i with
  | zero => exact M.laws.infinity.1.1
  | succ i h => exact M.laws.infinity.1.2 _ h

theorem num_lt (M : ZFCModel.{u}) {i r : Nat} (h : i < r) : M.mem (num M i) (num M r) := by
  induction r with
  | zero => exact (Nat.not_lt_zero i h).elim
  | succ r ih =>
    rw [num,M.mem_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · exact .inr (congrArg _ e)
    · exact .inl (ih e)

theorem num_ne (M : ZFCModel.{u}) {i r : Nat} (h : i ≠ r) : num M i ≠ num M r := by
  intro e
  rcases Nat.lt_or_gt_of_ne h with l|l
  · exact not_self M _ (show M.mem (num M r) (num M r) by
      have k := num_lt M l
      rwa [e] at k)
  · exact not_self M _ (show M.mem (num M i) (num M i) by
      have k := num_lt M l
      rwa [← e] at k)

theorem change_at {a z : M.obj} (hs : M.Map s n X) (hz : M.mem z X) :
    ∃ t, M.Map t n X ∧ (∀ i, M.mem i n → i ≠ a → M.app s i = M.app t i) ∧
      (M.mem a n → M.app t a = z) := by
  obtain ⟨r,h⟩ := M.relate n X (push a (push z (M.env s)))
    (fun w => (w 0 = w 2 ∧ w 1 = w 3) ∨ (w 0 ≠ w 2 ∧ M.atPair (w 4) (w 0) (w 1)))
    (by int16410)
  change M.Rel n X r (fun i y => (i = a ∧ y = z) ∨ (i ≠ a ∧ M.atPair s i y)) at h
  obtain ⟨t,ht,eq⟩ := select h (fun i hi => by
    by_cases e : i = a
    · exact ⟨z,hz,.inl ⟨e,rfl⟩⟩
    · exact ⟨_,(hs.2 _ hi).1,.inr ⟨e,(hs.2 _ hi).2⟩⟩)
  exact ⟨t,ht,fun i hi e => map_at hs ((eq _ hi).resolve_left (fun k => e k.1)).2,
    fun ha => ((eq _ ha).resolve_right (fun k => k.1 rfl)).2⟩

theorem constant (n : M.obj) {c : M.obj} (hc : M.mem c X) :
    ∃ s, M.Map s n X ∧ ∀ i, M.mem i n → M.app s i = c := by
  obtain ⟨r,h⟩ := M.relate n X (M.env c) (fun w => w 1 = w 2) (by int16410)
  exact select h (fun _ _ => ⟨_,hc,rfl⟩)

def Fits (M : ZFCModel.{u}) (n s : M.obj) (v : Nat → M.obj) :=
  ∀ i, M.mem (num M i) n → M.app s (num M i) = v i

theorem triple (n : M.obj) {a b c : M.obj}
    (ha : M.mem a X) (hb : M.mem b X) (hc : M.mem c X) :
    ∃ s, M.Map s n X ∧ Fits M n s (push a (push b (M.env c))) ∧
      ∀ i, M.mem i n → i ≠ num M 0 → i ≠ num M 1 → M.app s i = c := by
  obtain ⟨u,hu,k⟩ := constant n hc
  obtain ⟨v,hv,l,m⟩ := change_at (a := num M 1) hu hb
  obtain ⟨s,hs,p,q⟩ := change_at (a := num M 0) hv ha
  have tail (i) (hi : M.mem i n) (a : i ≠ num M 0) (b : i ≠ num M 1) :
      M.app s i = c := (p _ hi a).symm.trans ((l _ hi b).symm.trans (k _ hi))
  refine ⟨s,hs,?_,tail⟩
  rintro (_|_|i) hi
  · exact q hi
  · exact (p _ hi (num_ne M (by decide))).symm.trans (m hi)
  · exact tail _ hi (num_ne M (by omega)) (num_ne M (by omega))

abbrev Pred (M : ZFCModel.{u}) := M.obj → (Nat → M.obj) → Prop

def Represents (M : ZFCModel.{u}) (n X U D : M.obj) (P : Pred M) :=
  (∀ s, M.mem s D → M.mem s U) ∧
    ∀ s, M.mem s U → ∀ v, Fits M n s v → (M.mem s D ↔ P X v)

def Adm (M : ZFCModel.{u}) (P : Pred M) : Prop :=
  ∃ w : Nat, ∀ r : Nat, w ≤ r → ∀ X Y U V,
    codes M (num M r) X U → codes M (num M r) Y V →
    ∃ D E, Represents M (num M r) X U D P ∧ Represents M (num M r) Y V E P ∧
      ∀ H, Closed M (num M r) X Y U V H → M.atPair H D E

def test (M : ZFCModel.{u}) (i l : Nat) (b : Prop) : Pred M :=
  fun _ v => (b ∧ v i = v l) ∨ (¬b ∧ M.mem (v i) (v l))

theorem atom_set {i l : M.obj} (c : codes M n X U) (hi : M.mem i n) (hl : M.mem l n) (b : Prop) :
    ∃ D, atom M U D i l b := by
  have d : M.D (fun v => ∃ x y, M.atPair (v 0) (v 1) x ∧ M.atPair (v 0) (v 2) y ∧
      ((b ∧ x = y) ∨ (¬b ∧ M.mem x y))) := by
    by_cases p : b
    · simp only [p,true_and,not_true_eq_false,false_and,or_false]
      int16410
    · simp only [p,false_and,not_false_eq_true,true_and,false_or]
      int16410
  obtain ⟨D,h⟩ := M.cut U (push i (M.env l)) _ d
  refine ⟨D,fun s => (h s).trans (and_congr_right fun hs => ?_)⟩
  have m := (c s).mp hs
  change (∃ x y, M.atPair s i x ∧ M.atPair s l y ∧ ((b ∧ x = y) ∨ (¬b ∧ M.mem x y))) ↔ _
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    rwa [map_at m hx,map_at m hy]
  · exact fun h => ⟨_,_,(m.2 _ hi).2,(m.2 _ hl).2,h⟩

theorem atomic {i l : Nat} {b : Prop} (hi : M.mem (num M i) n) (hl : M.mem (num M l) n)
    (h : atom M U D (num M i) (num M l) b) : Represents M n X U D (test M i l b) := by
  refine ⟨fun s m => ((h s).mp m).1,fun s hs v hv => ?_⟩
  rw [h,and_iff_right hs,hv i hi,hv l hl]
  rfl

theorem tests (M : ZFCModel.{u}) (i l : Nat) (b : Prop) : Adm M (test M i l b) := by
  refine ⟨max i l + 1,fun r k X Y U V cu cv => ?_⟩
  have hi := num_lt M (show i < r by omega)
  have hl := num_lt M (show l < r by omega)
  obtain ⟨D,d⟩ := atom_set cu hi hl b
  obtain ⟨E,e⟩ := atom_set cv hi hl b
  refine ⟨D,E,atomic hi hl d,atomic hi hl e,fun H h => h.atoms _ _ hi hl _ _ ?_⟩
  by_cases p : b
  · rw [eq_true p] at d e
    exact .inl ⟨d,e⟩
  · rw [eq_false p] at d e
    exact .inr ⟨d,e⟩

theorem Adm.congr {P Q : Pred M} (h : Adm M P) (e : ∀ X v, P X v ↔ Q X v) : Adm M Q := by
  have eq : P = Q := funext fun X => funext fun v => propext (e X v)
  rwa [← eq]

theorem member (M : ZFCModel.{u}) (i l : Nat) : Adm M (fun _ v => M.mem (v i) (v l)) :=
  (tests M i l False).congr fun _ _ => by simp [test]

theorem equal (M : ZFCModel.{u}) (i l : Nat) : Adm M (fun _ v => v i = v l) :=
  (tests M i l True).congr fun _ _ => by simp [test]

end Emb

open Emb
variable {M : ZFCModel.{u}} {X Y j a b c : M.obj}

theorem Elementary.transfer3 {P : Pred M} (h : Elementary M X Y j) (hp : Adm M P)
    (ha : M.mem a X) (hb : M.mem b X) (hc : M.mem c X) :
    P X (push a (push b (M.env c))) ↔
    P Y (push (M.app j a) (push (M.app j b) (M.env (M.app j c)))) := by
  obtain ⟨n,q⟩ := hp
  obtain ⟨U,cu⟩ := M.map_space (num M n) X
  obtain ⟨V,cv⟩ := M.map_space (num M n) Y
  obtain ⟨D,E,d,e,hde⟩ := q n (Nat.le_refl _) X Y U V cu cv
  obtain ⟨s,ms,fs,ls⟩ := triple (num M n) ha hb hc
  obtain ⟨t,mt,ft,lt⟩ := triple (num M n) (h.1.2 _ ha).1 (h.1.2 _ hb).1 (h.1.2 _ hc).1
  have su := (cu s).mpr ms
  have tv := (cv t).mpr mt
  rw [← d.2 s su _ fs,← e.2 t tv _ ft]
  apply h.2.2 _ (num_mem M n) U V cu cv D E hde s t su tv
  intro i hi
  by_cases h0 : i = num M 0
  · subst i
    rw [ft _ hi,fs _ hi]
    rfl
  by_cases h1 : i = num M 1
  · subst i
    rw [ft _ hi,fs _ hi]
    rfl
  rw [lt _ hi h0 h1,ls _ hi h0 h1]

theorem Elementary.mem_iff (h : Elementary M X Y j) (ha : M.mem a X) (hb : M.mem b X) :
    M.mem (M.app j a) (M.app j b) ↔ M.mem a b :=
  (h.transfer3 (Emb.member M 0 1) ha hb hb).symm

end IU13B1.Large
