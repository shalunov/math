import Codes874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}
open F


def ConullFamily (M : Sets.{u}) (C I Z R : M.obj) : Prop :=
  maps M I C Z ∧ ∀ D, M.mem D R ↔ M.sub D Z ∧ AE M C I (fun w => M.mem w D)

def Hits (M : Sets.{u}) (C d I a D v : M.obj) : Prop :=
  ∃ o, M.mem o D ∧ Sample M C d I a v o

namespace ZF
variable (z : ZF M) {C I Z a G d Q D v R : M.obj}
include z
theorem conull_exists (hc : maps M M.omega M.two C) (I : M.obj) :
    ∃ Z R, ConullFamily M C I Z R := by
  obtain ⟨Z,hZ⟩ := z.maps_exists I C
  let p := Formula.all (.imp (.mem 0 2) (ex
    (both (openF 3 5 6 0) (both (budgetF 3 4 5 6 0 1)
      (.all (.imp (mapF 0 7 6) (.imp (neg (.mem 0 1)) (.mem 0 3))))))))
  obtain ⟨R,h⟩ := z.separation p (push M.omega (push M.two (push C (fun _ => I)))) (M.power Z)
  refine ⟨Z,R,hZ,fun E => ?_⟩
  rw [h,z.power_spec]
  apply and_congr_right
  intro _
  simp only [p,allH,impH,memH,exH,bothH,mapH z,negH,push]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  apply exists_congr
  intro U
  rw [z.openH _ _ _ _ _ rfl hc,z.budgetH _ _ _ _ _ _ _ rfl rfl hc]
  rfl

def joinF (N C d x y w : Nat) : Formula :=
  both (.mem w C) (.all (.imp (.mem 0 (N+1))
    (ex (ex (ex (ex (both (graphF (d+5) 4 3)
      (both (sucF 3 2)
        (both (graphF (x+5) 4 1)
          (both (graphF (y+5) 4 0)
            (both (graphF (w+5) 3 1) (graphF (w+5) 2 0))))))))))))
theorem joinH (s : Nat → M.obj) (n c j x y w : Nat)
    (hn : s n = M.omega) (hc : maps M M.omega M.two (s c))
    (hd : doubling M (s j)) (hx : M.mem (s x) (s c)) (hy : M.mem (s y) (s c)) :
    Formula.holds M.mem s (joinF n c j x y w) ↔ join M (s c) (s j) (s x) (s y) (s w) := by
  simp only [joinF,bothH,allH,impH,memH,exH,graphH z,sucH z,push,hn]
  apply and_congr_right
  intro hw
  have wm := (hc _).mp hw
  have xm := (hc _).mp hx
  have ym := (hc _).mp hy
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  constructor
  · rintro ⟨a,b,u,v',ea,rfl,eu,ev,wu,wv⟩
    rw [z.app_eq hd.1 ea,z.app_eq xm eu,z.app_eq ym ev,z.app_eq wm wu,z.app_eq wm wv]
    exact ⟨rfl,rfl⟩
  · rintro ⟨e1,e2⟩
    have dn := hd.1.2 t ht
    exact ⟨_,_,_,_,dn.2,rfl,(xm.2 t ht).2,(ym.2 t ht).2,(z.graph_iff wm dn.1).mpr e1,
      (z.graph_iff wm (z.infinity.1.2 _ dn.1)).mpr e2⟩

def sampleF (N C d I a v o : Nat) : Formula :=
  ex (both (.mem 0 (o+1)) (.all (.imp (.mem 0 (I+2))
    (ex (ex (ex (ex (both (graphF (a+6) 4 3)
      (both (graphF (v+6) 4 2) (both (graphF 5 4 1)
        (both (joinF (N+6) (C+6) (d+6) 3 2 0) (.mem 0 1))))))))))))

theorem sampleH (s : Nat → M.obj) (n c j i b u o : Nat)
    (hn : s n = M.omega) (hc : maps M M.omega M.two (s c)) (hd : doubling M (s j))
    (ha : M.Map (s b) (s i) (s c)) (hu : M.Map (s u) (s i) (s c))
    (ho : ∀ x, M.mem x (s o) → tuple M (s c) (s i) x) :
    Formula.holds M.mem s (sampleF n c j i b u o) ↔
      Sample M (s c) (s j) (s i) (s b) (s u) (s o) := by
  simp only [sampleF,exH,bothH,memH,allH,impH,graphH z,push]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have xm := (ho x hx).1
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have ba := ha.2 k hk
  have vu := hu.2 k hk
  constructor
  · rintro ⟨a',u',r,w,ea,eu,er,q,h⟩
    have ac := ba.1
    have vc := vu.1
    rw [z.app_eq ha ea] at ac ⊢
    rw [z.app_eq hu eu] at vc ⊢
    rw [z.app_eq xm er]
    rw [z.joinH (push w (push r (push u' (push a' (push k (push x s)))))) (n+6) (c+6) (j+6) 3 2 0 hn hc hd ac vc] at q
    exact ⟨w,q,h⟩
  · rintro ⟨w,hw,h⟩
    refine ⟨_,_,_,w,ba.2,vu.2,(xm.2 _ hk).2,?_,h⟩
    rw [z.joinH (push w (push (M.app x k) (push (M.app (s u) k) (push (M.app (s b) k) (push k (push x s)))))) (n+6) (c+6) (j+6) 3 2 0 hn hc hd ba.1 vu.1]
    exact hw

theorem pullback (hc : maps M M.omega M.two C) (hd : doubling M d)
    (ha : M.Map a I C) (hz : maps M I C Z)
    (ht : ∀ o, M.mem o D → ∀ x, M.mem x o → tuple M C I x) :
    ∃ E, M.sub E Z ∧ ∀ v, M.mem v Z → (M.mem v E ↔ Hits M C d I a D v) := by
  let p := ex (both (.mem 0 2) (sampleF 3 4 5 6 7 1 0))
  obtain ⟨E,h⟩ := z.separation p (push D (push M.omega
    (push C (push d (push I (fun _ => a)))))) Z
  refine ⟨E,fun v hv => ((h v).mp hv).1,fun v hv => ?_⟩
  have ev := h v
  simp only [p,exH,bothH,memH,push] at ev
  rw [ev]
  apply Iff.trans (and_iff_right hv)
  apply exists_congr
  intro o
  apply and_congr_right
  intro ho
  exact z.sampleH _ _ _ _ _ _ _ _ rfl hc hd ha ((hz _).mp hv) (ht _ ho)

omit z in
theorem conull_iff {P : M.obj → Prop} (hr : ConullFamily M C I Z R)
    (h : ∃ E, M.sub E Z ∧ ∀ v, M.mem v Z → (M.mem v E ↔ P v)) :
    AE M C I P ↔ Large M Z R P := by
  constructor
  · intro r
    obtain ⟨E,e,q⟩ := h
    exact ⟨E,(hr.2 E).mpr ⟨e,ae_mono r (fun w hw => (q w ((hr.1 w).mpr hw)).mpr)⟩,q⟩
  · rintro ⟨E,he,q⟩
    exact ae_mono (((hr.2 E).mp he).2) fun w hw => (q w ((hr.1 w).mpr hw)).mp

theorem image_test (hc : maps M M.omega M.two C) (hd : doubling M d)
    (ha : action M C I a G) (hq : Quotient M C I G Q)
    (hr : ConullFamily M C I Z R) (hD : M.sub D Q) :
    FullImage M C d I a D ↔ Large M Z R (Hits M C d I a D) := by
  apply conull_iff hr
  apply z.pullback hc hd ha.1 hr.1
  intro o ho x hx
  obtain ⟨_,_,q⟩ := (hq o).mp (hD _ ho)
  exact ((q x).mp hx).1
end ZF
#print axioms ZF.conull_exists
#print axioms ZF.image_test
end IU874
