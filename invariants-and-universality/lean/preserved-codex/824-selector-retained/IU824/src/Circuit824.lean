import Address824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
open IU16410
namespace Brief824.Circuit
universe u
variable {M : Sets.{u}}

def truth (M : Sets.{u}) (E A B V t : M.obj) :=
  M.mem t A ∨ M.mem t B ∧ ∀ w, nat M w → M.atPair E t w → ¬ M.mem w V
def output (M : Sets.{u}) (E A B V W : M.obj) :=
  ∀ t, M.mem t W ↔ nat M t ∧ truth M E A B V t
def pre (M : Sets.{u}) (E A B V : M.obj) :=
  ∃ W, output M E A B V W ∧ ∀ t, nat M t → truth M E A B W t → M.mem t V

namespace F
open Syntax
def tr (w E A B V t : Nat) :=
  either (.mem t A) (both (.mem t B) (.all (.imp (.mem 0 (w+1))
    (.imp (cell (E+1) (t+1) 0) (neg (.mem 0 (V+1)))))))
def out (w E A B V W : Nat) : Formula :=
  .all (equiv (.mem 0 (W+1)) (both (.mem 0 (w+1)) (tr (w+1) (E+1) (A+1) (B+1) (V+1) 0)))
def preF (w E A B V : Nat) : Formula :=
  someQ (both (out (w+1) (E+1) (A+1) (B+1) (V+1) 0)
    (.all (.imp (.mem 0 (w+2)) (.imp (tr (w+2) (E+2) (A+2) (B+2) 1 0) (.mem 0 (V+2))))))
variable (h : ZF M) (s : Nat → M.obj) (w E A B V : Nat)
include h
theorem tr_ok (t : Nat) (hw : s w = M.omega) :
    (tr w E A B V t).holds M.mem s ↔ truth M (s E) (s A) (s B) (s V) (s t) := by
  simp only [tr,either_ok,both_ok,all_ok,imp_ok,mem_ok,cell_ok _ h,neg_ok,push,hw,truth,nat]
theorem out_ok (W : Nat) (hw : s w = M.omega) :
    (out w E A B V W).holds M.mem s ↔ output M (s E) (s A) (s B) (s V) (s W) := by
  rw [out,all_ok]
  apply forall_congr'
  intro t
  rw [equiv_ok,mem_ok,both_ok,mem_ok,tr_ok h (push t s) (w+1) _ _ _ _ _ hw]
  simp only [push,hw,nat]
theorem pre_ok (hw : s w = M.omega) :
    (preF w E A B V).holds M.mem s ↔ pre M (s E) (s A) (s B) (s V) := by
  rw [preF,some_ok]
  apply exists_congr
  intro t
  rw [both_ok,out_ok h (push t s) (w+1) _ _ _ _ _ hw,all_ok]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  rw [imp_ok,mem_ok,imp_ok,mem_ok,tr_ok h (push a (push t s)) (w+2) _ _ _ _ _ hw]
  simp only [push,hw,nat]
end F

open Syntax
variable (h : ZF M) {E A B V W : M.obj}
include h

theorem produce (E A B V : M.obj) : ∃ W, output M E A B V W := by
  obtain ⟨W,hw⟩ := h.separation (F.tr 1 2 3 4 5 0)
    (push M.omega (push E (push A (push B fun _ => V)))) M.omega
  refine ⟨W,fun t => ?_⟩
  rw [hw,F.tr_ok h _ _ _ _ _ _ _ rfl]
  rfl

omit h in
theorem anti {U T : M.obj} (op : output M E A B V W)
    (oq : output M E A B U T) (sub : M.sub V U) : M.sub T W := by
  intro t ht
  obtain ⟨nt,x⟩ := (oq t).mp ht
  apply (op t).mpr
  refine ⟨nt,?_⟩
  rcases x with ax | ⟨bx,n⟩
  · exact .inl ax
  exact .inr ⟨bx,fun w nw tw wv => n w nw tw (sub _ wv)⟩

theorem cycle (E A B : M.obj) : ∃ V W, output M E A B V W ∧ output M E A B W V := by
  obtain ⟨L,hl⟩ := h.separation (.all (.imp (F.preF 2 3 4 5 0) (.mem 1 0)))
    (push M.omega (push E (push A fun _ => B))) M.omega
  have l : ∀ t, M.mem t L ↔ nat M t ∧ ∀ U, pre M E A B U → M.mem t U := by
    intro t
    rw [hl,all_ok]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro u
    rw [imp_ok,F.pre_ok h _ _ _ _ _ _ rfl,mem_ok]
    rfl
  obtain ⟨J,hj⟩ := produce h E A B L
  obtain ⟨K,hk⟩ := produce h E A B J
  have kl : M.sub K L := by
    intro t ht
    obtain ⟨nt,_⟩ := (hk _).mp ht
    apply (l t).mpr
    refine ⟨nt,?_⟩
    rintro U ⟨Y,hy,closed⟩
    have lu : M.sub L U := fun x hx => ((l _).mp hx).2 U ⟨Y,hy,closed⟩
    have yj := anti hj hy lu
    obtain ⟨D,hd⟩ := produce h E A B Y
    exact closed _ nt ((hd t).mp (anti hd hk yj t ht)).2
  obtain ⟨P,hp⟩ := produce h E A B K
  have jp := anti hp hj kl
  have pk : pre M E A B K := by
    refine ⟨P,hp,?_⟩
    intro t nt u
    obtain ⟨Q,hq⟩ := produce h E A B P
    exact anti hk hq jp _ ((hq _).mpr ⟨nt,u⟩)
  have eq : L = K := h.ext _ _ fun t => ⟨fun ht => ((l _).mp ht).2 _ pk,kl _⟩
  exact ⟨L,J,hj,by rw [eq]; exact hk⟩

theorem agree (wf : Rank.wf M M.omega E) (sv : M.sub V M.omega) (sw : M.sub W M.omega)
    (local_eq : ∀ t, nat M t → (∀ y, nat M y → M.atPair E t y → (M.mem y V ↔ M.mem y W)) →
      (M.mem t V ↔ M.mem t W)) : V = W := by
  obtain ⟨D,hd⟩ := h.separation (neg (equiv (.mem 0 1) (.mem 0 2))) (push V fun _ => W) M.omega
  have d : ∀ t, M.mem t D ↔ nat M t ∧ ¬ (M.mem t V ↔ M.mem t W) := by
    intro t
    rw [hd,neg_ok,equiv_ok,mem_ok,mem_ok]
    rfl
  apply h.ext
  intro x
  apply Classical.byContradiction
  intro diff
  have nx : nat M x := by
    apply Classical.byContradiction
    intro n
    exact diff ⟨fun a => False.elim (n (sv x a)),fun a => False.elim (n (sw x a))⟩
  obtain ⟨t,ht,least⟩ := wf D (fun _ u => ((d _).mp u).1) (h.ne_empty ((d x).mpr ⟨nx,diff⟩))
  apply ((d t).mp ht).2
  exact local_eq t ((d t).mp ht).1 fun w nw tw =>
    Classical.byContradiction fun bad => least w ((d _).mpr ⟨nw,bad⟩) tw

omit h in
theorem truth_local {t : M.obj}
    (e : ∀ y, nat M y → M.atPair E t y → (M.mem y V ↔ M.mem y W)) :
    truth M E A B V t ↔ truth M E A B W t := by
  apply or_congr_right
  apply and_congr_right
  intro _
  exact forall_congr' fun w => imp_congr_right fun nw =>
    imp_congr_right fun tw => not_congr (e w nw tw)

theorem sync (wf : Rank.wf M M.omega E) (p : output M E A B V W)
    (q : output M E A B W V) : V = W := by
  apply agree h wf (fun x u => ((q x).mp u).1) (fun x u => ((p x).mp u).1)
  intro t _ e
  rw [p t,q t]
  exact and_congr_right fun _ => (truth_local e).symm

theorem unique (wf : Rank.wf M M.omega E) (p : output M E A B V V)
    (q : output M E A B W W) : V = W := by
  apply agree h wf (fun x u => ((p x).mp u).1) (fun x u => ((q x).mp u).1)
  intro t _ e
  rw [p t,q t]
  exact and_congr_right fun _ => truth_local e

theorem fixed (wf : Rank.wf M M.omega E) (A B : M.obj) : ∃ V, output M E A B V V := by
  obtain ⟨V,W,p,q⟩ := cycle h E A B
  have e := sync h wf p q
  subst W
  exact ⟨V,p⟩
end Brief824.Circuit
