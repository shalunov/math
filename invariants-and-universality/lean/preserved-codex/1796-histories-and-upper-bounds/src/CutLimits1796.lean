import ClarksonCuts1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R W U f g x y A : M.obj}

def Limited (M : ZFCModel.{0}) (U f : M.obj) :=
  ∃ a : Radius M, Large M U (fun i => M.mem (frac a) (M.app f i))

def CutLimit (M : ZFCModel.{0}) (U f x : M.obj) :=
  ∀ b : Radius M, M.mem (frac b) x ↔
    ∃ a, Strict a b ∧ Large M U (fun i => M.mem (frac a) (M.app f i))

def UpperOften (M : ZFCModel.{0}) (U f a : M.obj) :=
  ∃ B, M.mem B U ∧ ∀ i v, M.mem i B → M.atPair f i v → M.mem a v

theorem often_iff (u : MaxFIP M W U) (m : M.Map f W R) (a : M.obj) :
    UpperOften M U f a ↔ Large M U (fun i => M.mem a (M.app f i)) := by
  refine ⟨?_,?_⟩
  · rintro ⟨B,t,e⟩
    exact ⟨B,t,fun _ h => e _ _ h (m.2 _ (u.sub t _ h)).2⟩
  · rintro ⟨B,t,e⟩
    refine ⟨B,t,fun _ _ h k => ?_⟩
    rw [← map_at m k]
    exact e _ h

theorem cut_limit (u : MaxFIP M W U) (q : Fractions M Q)
    (m : M.Map f W R) (b : Limited M U f) :
    ∃ x, UpperCut M Q x ∧ CutLimit M U f x := by
  obtain ⟨L,d⟩ := M.cut Q (push U (M.env f))
    (fun s => UpperOften M (s 1) (s 2) (s 0)) (by unfold UpperOften; sets16410)
  have v (a : Radius M) : M.mem (frac a) L ↔ Large M U (fun i => M.mem (frac a) (M.app f i)) :=
    (d _).trans ((and_iff_right (q.has a)).trans (often_iff u m _))
  obtain ⟨a,t⟩ := b
  obtain ⟨x,h,e⟩ := round_bounds q (L := L) (fun _ i => ((d _).mp i).1) ⟨a,(v _).mpr t⟩
  exact ⟨x,h,fun r => (e _).trans (exists_congr (fun i => and_congr_right (fun _ => v i)))⟩

theorem CutLimit.high (h : CutLimit M U f x) (u : MaxFIP M W U)
    (line : CutLine M Q R) (m : M.Map f W R) {b : Radius M} (t : M.mem (frac b) x) :
    Large M U (fun i => M.mem (frac b) (M.app f i)) := by
  obtain ⟨a,l,B,v,k⟩ := (h _).mp t
  exact ⟨B,v,fun i hi => ((line _).mp (m.2 _ (u.sub v _ hi)).1).upper a b l.1 (k i hi)⟩

theorem CutLimit.low (h : CutLimit M U f x) (u : MaxFIP M W U)
    (m : M.Map f W R) {a b : Radius M} (l : Strict a b) (n : ¬M.mem (frac b) x) :
    Large M U (fun i => ¬M.mem (frac a) (M.app f i)) := by
  obtain ⟨P,p⟩ := M.cut W (push f (M.env (frac a)))
    (fun s => ∃ v, M.atPair (s 1) (s 0) v ∧ M.mem (s 2) v) (by sets16410)
  change ∀ i, M.mem i P ↔ M.mem i W ∧ ∃ v, M.atPair f i v ∧ M.mem (frac a) v at p
  obtain ⟨B,c⟩ := M.cut W (M.env P) (fun s => ¬M.mem (s 0) (s 1)) (by sets16410)
  change ∀ i, M.mem i B ↔ M.mem i W ∧ ¬M.mem i P at c
  rcases u.either (fun _ e => ((p _).mp e).1) c with v|v
  · apply False.elim
    apply n
    refine (h _).mpr ⟨a,l,P,v,?_⟩
    intro i hi
    obtain ⟨y,k,t⟩ := ((p _).mp hi).2
    rw [map_at m k]
    exact t
  · exact ⟨B,v,fun _ i k => ((c _).mp i).2 ((p _).mpr
      ⟨u.sub v _ i,_,(m.2 _ (u.sub v _ i)).2,k⟩)⟩

theorem CutLimit.order (h : CutLimit M U f x) (e : CutLimit M U g y)
    (u : MaxFIP M W U) (q : Fractions M Q) (hy : UpperCut M Q y)
    (l : Large M U (fun i => M.sub (M.app g i) (M.app f i))) : M.sub y x := by
  intro t ht
  obtain ⟨b,rfl⟩ := (q _).mp (hy.sub _ ht)
  obtain ⟨a,w,v⟩ := (e _).mp ht
  exact (h _).mpr ⟨a,w,(l.both v u).mono (fun _ z => z.1 _ z.2)⟩

theorem CutLimit.exact_value (h : CutLimit M U f x)
    (u : MaxFIP M W U) (q : Fractions M Q) (hx : UpperCut M Q x) (hy : UpperCut M Q y)
    (e : Large M U (fun i => M.app f i = y)) : x = y := by
  apply M.laws.ext
  intro t
  constructor
  · intro ht
    obtain ⟨b,rfl⟩ := (q _).mp (hx.sub _ ht)
    obtain ⟨a,l,v⟩ := (h _).mp ht
    obtain ⟨i,_,k,j⟩ := (e.both v u).hit u
    rw [k] at j
    exact hy.upper _ _ l.1 j
  · intro ht
    obtain ⟨b,rfl⟩ := (q _).mp (hy.sub _ ht)
    obtain ⟨a,l,v⟩ := hy.round b ht
    exact (h _).mpr ⟨a,l,e.mono (fun _ k => k.symm ▸ v)⟩

end IU1796.History
