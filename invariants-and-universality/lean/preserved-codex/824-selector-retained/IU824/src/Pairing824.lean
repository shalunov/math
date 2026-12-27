import Finite824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824
universe u v
variable {N : Sets.{u}} {M : Sets.{v}}

namespace Inner
variable (j : Inner N M)
theorem injon {g X Y : N.obj} (hg : N.Map g X Y) :
    M.InjOn (j.i g) (j.i X) ↔ N.InjOn g X := by
  constructor
  · intro hm a b ha hb e
    apply j.inj
    apply hm _ _ ((j.mem ..).mpr ha) ((j.mem ..).mpr hb)
    rw [j.app hg ha,j.app hg hb,e]
  · intro hn a b ha hb e
    obtain ⟨x,hx,rfl⟩ := j.unpack ha
    obtain ⟨y,hy,rfl⟩ := j.unpack hb
    rw [j.app hg hx,j.app hg hy] at e
    exact congrArg j.i (hn _ _ hx hy (j.inj e))

theorem onto {g X Y : N.obj} (hg : N.Map g X Y) :
    M.Onto (j.i g) (j.i X) (j.i Y) ↔ N.Onto g X Y := by
  constructor
  · intro hm a ha
    obtain ⟨b,hb,e⟩ := hm _ ((j.mem ..).mpr ha)
    obtain ⟨x,hx,rfl⟩ := j.unpack hb
    rw [j.app hg hx] at e
    exact ⟨x,hx,j.inj e⟩
  · intro hn a ha
    obtain ⟨x,hx,rfl⟩ := j.unpack ha
    obtain ⟨y,hy,e⟩ := hn _ hx
    exact ⟨_,(j.mem ..).mpr hy,(j.app hg hy).trans (congrArg j.i e)⟩

theorem equinum {k : N.obj} (hk : nat N k) (X : N.obj) :
    M.Equinum (j.i k) (j.i X) ↔ N.Equinum k X := by
  constructor
  · rintro ⟨g,hg,injg,ontog⟩
    obtain ⟨f,rfl⟩ := j.finite_graph ((j.nat_iff ..).mpr hk) hg
    have hf := (j.map_iff ..).mp hg
    exact ⟨f,hf,(j.injon hf).mp injg,(j.onto hf).mp ontog⟩
  · rintro ⟨f,hf,injf,ontof⟩
    exact ⟨_,(j.map_iff ..).mpr hf,(j.injon hf).mpr injf,(j.onto hf).mpr ontof⟩
end Inner

def before (M : Sets.{v}) (i j a b : M.obj) :=
  nat M a ∧ nat M b ∧ ∃ c d, MaxAt M a b c ∧ MaxAt M i j d ∧
    (M.mem c d ∨ (c = d ∧ (M.mem a i ∨ (a = i ∧ M.mem b j))))

def segment (M : Sets.{v}) (i j S : M.obj) :=
  ∀ t, M.mem t S ↔ ∃ a b, t = M.ordered a b ∧ before M i j a b

namespace Syntax
def mx (a b c : Nat) :=
  either (both (.eq c a) (either (.eq a b) (.mem b a))) (both (.eq c b) (.mem a b))
def earlier (w i j a b : Nat) :=
  both (.mem a w) (both (.mem b w)
  (someQ (someQ (both (mx (a+2) (b+2) 1) (both (mx (i+2) (j+2) 0)
    (either (.mem 1 0) (both (.eq 1 0)
      (either (.mem (a+2) (i+2)) (both (.eq (a+2) (i+2)) (.mem (b+2) (j+2)))))))))))
def segmem (w i j t : Nat) :=
  someQ (someQ (both (ord (t+2) 1 0) (earlier (w+2) (i+2) (j+2) 1 0)))
theorem mx_ok (s : Nat → M.obj) (a b c : Nat) :
    (mx a b c).holds M.mem s ↔ MaxAt M (s a) (s b) (s c) := by
  simp only [mx,both_ok,either_ok,eq_ok,mem_ok,MaxAt]
theorem earlier_ok (s : Nat → M.obj) (w i j a b : Nat) (hw : s w = M.omega) :
    (earlier w i j a b).holds M.mem s ↔ before M (s i) (s j) (s a) (s b) := by
  simp only [earlier, some_ok,both_ok,mx_ok,either_ok,eq_ok,mem_ok,push,hw,before,nat]
theorem segmem_ok (h : ZF M) (s : Nat → M.obj) (w i j t : Nat) (hw : s w = M.omega) :
    (segmem w i j t).holds M.mem s ↔ ∃ a b, s t = M.ordered a b ∧ before M (s i) (s j) a b := by
  simp only [segmem,some_ok,both_ok,ord_ok _ h]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  exact and_congr_right fun _ => earlier_ok _ _ _ _ _ _ hw
end Syntax

namespace ZF
theorem segment_exists (h : ZF M) (i j : M.obj) : ∃ S, segment M i j S := by
  obtain ⟨S,hS⟩ := h.separation (Syntax.segmem 1 2 3 0) (push M.omega (push i fun _ => j))
    (M.power (M.power M.omega))
  refine ⟨S,fun t => ?_⟩
  rw [hS,Syntax.segmem_ok h _ _ _ _ _ rfl]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  obtain ⟨a,b,rfl,ha,hb,_⟩ := e
  exact h.ordered_in ha hb
end ZF

theorem idx_segment {i j k S : M.obj} (h : ZF M) (hs : segment M i j S) :
    idx M i j k ↔ nat M i ∧ nat M j ∧ nat M k ∧ M.Equinum k S := by
  constructor
  · rintro ⟨hi,hj,hk,T,eq,t⟩
    have e : T = S := by
      apply h.ext
      intro x
      rw [t,hs]
      constructor
      · rintro ⟨a,b,c,d,ha,hb,rfl,hc,hd,rel⟩
        exact ⟨a,b,rfl,ha,hb,c,d,hc,hd,rel⟩
      · rintro ⟨a,b,rfl,ha,hb,c,d,hc,hd,rel⟩
        exact ⟨a,b,c,d,ha,hb,rfl,hc,hd,rel⟩
    exact ⟨hi,hj,hk,e ▸ eq⟩
  · rintro ⟨hi,hj,hk,eq⟩
    refine ⟨hi,hj,hk,S,eq,fun x => ?_⟩
    rw [hs]
    constructor
    · rintro ⟨a,b,rfl,ha,hb,c,d,hc,hd,rel⟩
      exact ⟨a,b,c,d,ha,hb,rfl,hc,hd,rel⟩
    · rintro ⟨a,b,c,d,ha,hb,rfl,hc,hd,rel⟩
      exact ⟨a,b,rfl,ha,hb,c,d,hc,hd,rel⟩

namespace Inner
variable (j : Inner N M)
theorem eq_iff (a b : N.obj) : j.i a = j.i b ↔ a = b := ⟨j.inj,congrArg _⟩
theorem max_back {a b : N.obj} {c : M.obj} (e : MaxAt M (j.i a) (j.i b) c) :
    ∃ d, j.i d = c := by
  rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact ⟨_,rfl⟩

theorem earlier (i l a b : N.obj) :
    before M (j.i i) (j.i l) (j.i a) (j.i b) ↔ before N i l a b := by
  unfold before
  rw [j.nat_iff,j.nat_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c,d,hc,hd,e⟩
    obtain ⟨x,rfl⟩ := j.max_back hc
    obtain ⟨y,rfl⟩ := j.max_back hd
    refine ⟨x,y,?_⟩
    simpa only [MaxAt,j.mem,j.eq_iff] using And.intro hc (And.intro hd e)
  · rintro ⟨c,d,hc,hd,e⟩
    refine ⟨j.i c,j.i d,?_⟩
    simpa only [MaxAt,j.mem,j.eq_iff] using And.intro hc (And.intro hd e)
theorem seg {i l S : N.obj} (hs : segment N i l S) :
    segment M (j.i i) (j.i l) (j.i S) := by
  intro t
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := j.unpack ht
    obtain ⟨a,b,rfl,e⟩ := (hs x).mp hx
    exact ⟨_,_,j.ordered a b,(j.earlier ..).mpr e⟩
  · rintro ⟨a,b,rfl,e⟩
    obtain ⟨x,_,rfl⟩ := j.nat_back e.1
    obtain ⟨y,_,rfl⟩ := j.nat_back e.2.1
    rw [← j.ordered,j.mem,hs]
    exact ⟨x,y,rfl,(j.earlier ..).mp e⟩
theorem idx_iff (i l k : N.obj) : idx M (j.i i) (j.i l) (j.i k) ↔ idx N i l k := by
  obtain ⟨S,hs⟩ := j.inside.segment_exists i l
  rw [idx_segment j.outside (j.seg hs),idx_segment j.inside hs,j.nat_iff,j.nat_iff,j.nat_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hk => j.equinum hk _
theorem edge_iff {p : N.obj} (hp : real N p) (a b : N.obj) :
    edge M (j.i p) (j.i a) (j.i b) ↔ edge N p a b := by
  constructor
  · rintro ⟨k,hk,e⟩
    obtain ⟨c,hc,rfl⟩ := j.nat_back hk.2.2.1
    rw [j.app hp hc,← j.one,j.eq_iff] at e
    exact ⟨c,(j.idx_iff ..).mp hk,e⟩
  · rintro ⟨k,hk,e⟩
    refine ⟨_,(j.idx_iff ..).mpr hk,?_⟩
    rw [j.app hp hk.2.2.1,e,j.one]
end Inner
end Brief824
