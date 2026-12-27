import Induced874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}
open F

namespace ZF
variable (z : ZF M) {n C I E U k : M.obj}
include z

def subF (a b : Nat) : Formula := .all (.imp (.mem 0 (a+1)) (.mem 0 (b+1)))
omit z in
theorem subH (s : Nat → M.obj) (a b : Nat) :
    Formula.holds M.mem s (subF a b) ↔ M.sub (s a) (s b) := by
  simp only [subF,allH,impH,memH,push]
  rfl

def mapsF (a b E : Nat) : Formula :=
  .all (iffF (.mem 0 (E+1)) (mapF 0 (a+1) (b+1)))
theorem mapsH (s : Nat → M.obj) (a b e : Nat) :
    Formula.holds M.mem s (mapsF a b e) ↔ maps M (s a) (s b) (s e) := by
  simp only [mapsF,allH,iffH,memH,mapH z,push]
  rfl

def atMostF (a b : Nat) : Formula :=
  ex (both (mapF 0 (a+1) (b+1)) (injF 0))
theorem atMostH (s : Nat → M.obj) (a b : Nat) :
    Formula.holds M.mem s (atMostF a b) ↔ M.AtMost (s a) (s b) := by
  rw [atMostF,exH]
  apply exists_congr
  intro f
  rw [bothH,z.mapH]
  apply and_congr_right
  intro hf
  exact z.injH _ _ hf

def prodF (a b t : Nat) : Formula :=
  .all (iffF (.mem 0 (t+1)) (ex (ex (both (.mem 1 (a+3))
    (both (.mem 0 (b+3)) (orderedF 2 1 0))))))
theorem prodH (s : Nat → M.obj) (a b t : Nat) :
    Formula.holds M.mem s (prodF a b t) ↔ product M (s a) (s b) (s t) := by
  simp only [prodF,allH,iffH,exH,bothH,memH,orderedH z,push]
  rfl

theorem startsH (s : Nat → M.obj) (i j x y : Nat)
    {A B : M.obj} (ha : maps M A M.two C) (hb : maps M B M.two E)
    (hx : M.Map (s x) (s i) C) (hy : M.Map (s y) (s i) E)
    (ja : M.sub (s j) A) (jb : M.sub (s j) B) :
    Formula.holds M.mem s (sameF i j x y) ↔ same M (s i) (s x) (s y) (s j) := by
  simp only [sameF,allH,impH,memH,exH,bothH,graphH z,push]
  constructor
  · intro r u hu v hv
    obtain ⟨a,b,t,ea,eb,qa,qb⟩ := r _ hu _ hv
    have ah := (ha _).mp (hx.2 _ hu).1
    have bh := (hb _).mp (hy.2 _ hu).1
    rw [z.app_eq hx ea] at ah ⊢
    rw [z.app_eq hy eb] at bh ⊢
    exact (z.app_eq ah qa).trans (z.app_eq bh qb).symm
  · intro h u hu v hv
    have ah := (ha _).mp (hx.2 _ hu).1
    have bh := (hb _).mp (hy.2 _ hu).1
    exact ⟨_,_,_,(hx.2 _ hu).2,(hy.2 _ hu).2,(ah.2 _ (ja _ hv)).2,
      (z.graph_iff bh (jb _ hv)).mpr (h _ hu _ hv).symm⟩

def openF (N C I U : Nat) : Formula :=
  .all (.imp (.mem 0 (U+1)) (both (mapF 0 (I+1) (C+1))
    (ex (both (.mem 0 (N+2)) (.all (.imp (mapF 0 (I+3) (C+3))
      (.imp (sameF (I+3) 1 2 0) (.mem 0 (U+3)))))))))
theorem openH (s : Nat → M.obj) (N c i u : Nat)
    (hn : s N = M.omega) (hc : maps M M.omega M.two (s c)) :
    Formula.holds M.mem s (openF N c i u) ↔ OpenEvent M (s c) (s i) (s u) := by
  simp only [openF,allH,impH,memH,bothH,exH,mapH z,push,hn]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  apply and_congr_right
  intro hx
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  exact imp_congr (z.startsH _ _ _ _ _ hc hc hx hy (z.omega_trans _ hj)
    (z.omega_trans _ hj)) Iff.rfl

def levelF (T C I U n B W : Nat) : Formula :=
  both (ex (both (mapsF (n+1) (T+1) 0) (mapsF (I+1) 0 (W+1))))
    (.all (iffF (.mem 0 (B+1)) (both (.mem 0 (W+1))
      (.all (.imp (mapF 0 (I+2) (C+2))
        (.imp (sameF (I+2) (n+2) 0 1) (.mem 0 (U+2))))))))

theorem levelH (s : Nat → M.obj) (t c i u j b w : Nat)
    (ht : s t = M.two) (hc : maps M M.omega M.two (s c)) (hn : M.mem (s j) M.omega) :
    Formula.holds M.mem s (levelF t c i u j b w) ↔
      Level M (s c) (s i) (s u) (s j) (s b) (s w) := by
  simp only [levelF,bothH,exH,mapsH z,allH,iffH,memH,impH,mapH z,push,ht]
  apply and_congr_right
  rintro ⟨E,he,hw⟩
  apply forall_congr'
  intro v
  apply iff_congr Iff.rfl
  apply and_congr_right
  intro hv
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  exact imp_congr (z.startsH _ _ _ _ _ hc he hx ((hw _).mp hv) (z.omega_trans _ hn)
    (fun _ h => h)) Iff.rfl

def budgetF (N T C I U k : Nat) : Formula :=
  .all (.imp (.mem 0 (N+1)) (.all (.all (.all (.all
    (.imp (levelF (T+5) (C+5) (I+5) (U+5) 4 3 2)
      (.imp (mapsF (k+5) (T+5) 1) (.imp (prodF 3 1 0) (atMostF 0 2)))))))))
theorem budgetH (s : Nat → M.obj) (n t c i u r : Nat)
    (hn : s n = M.omega) (ht : s t = M.two) (hc : maps M M.omega M.two (s c)) :
    Formula.holds M.mem s (budgetF n t c i u r) ↔ Budget M (s c) (s i) (s u) (s r) := by
  rw [z.dyadic_bound hc]
  simp only [budgetF,allH,impH,memH,mapsH z,prodH z,atMostH z,push,hn,ht]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  apply forall_congr'
  intro B
  apply forall_congr'
  intro W
  apply forall_congr'
  intro K
  apply forall_congr'
  intro A
  exact imp_congr (z.levelH _ _ _ _ _ _ _ _ ht hc hj) Iff.rfl
end ZF
end IU874
