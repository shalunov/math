import FirstJump.Transfer.Internal.Search

/-! First crossing of a rational input. The strict lower cut of a binary scalar is given by its prefix endpoints. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {a b f x : Fn M} {z r y U V : Real M} {i j k m n w : N M}

open RR.Internal.Rounding
variable {l p d q : N M}

def Below (z : Real M) (t : N M) :=
  ∃ m, stretch (lo t) m < times (rank z m) (hi t)
def Cross (x : Fn M) (k t i : N M) :=
  stretch (lo t) (plus (S i) k) < times (x (S i)) (hi t)
def fracP (x : Fn M) (k t i : N M) :=
  cut (stretch (lo t) (plus (S i) k)) (times (ev (x i)) (hi t))
def fracQ (x : Fn M) (t i : N M) := times (inc x i) (hi t)
def answer (x a : Fn M) (k t i : N M) :=
  cp (line a i (fracP x k t i) (fracQ x t i)) (stretch (fracQ x t i) (S i))

theorem checkCross (u : Computes f x) (k : N M) :
    Check f (fun t => Cross x k (lo t) (hi t)) :=
  Check.lt (shiftPC ident.left.left (ident.right.succ.add (kon _)))
    (multPC (u.ap ident.right.succ) ident.left.right)

theorem answerPC (u : Computes f x) (v : Computes f a) (k : N M) :
    Computes f (fun t => answer x a k (lo t) (hi t)) := by
  have l := u.ap ident.right
  have p := (shiftPC ident.left.left (ident.right.succ.add (kon k))).cut
    (multPC (l.add l) ident.left.right)
  have q := multPC (incPC u ident.right) ident.left.right
  exact (linePC v ident.right p q).pair (shiftPC q ident.right.succ)

theorem cross_iff (u : Inside a) (v : Inside b) (h : Name r b)
    (l : ∀ n, clock a b k n ≤ rank r (plus n k)) (t : N M) :
    (∃ i, Cross (clock a b k) k t i) ↔ Below r t := by
  constructor
  · rintro ⟨i,e⟩
    exact ⟨plus (S i) k,tll e (times_mono (l _) _)⟩
  rintro ⟨m,e⟩
  obtain ⟨n,s⟩ := h.near m
  have q := stretch_lt (plus n (S k)) e
  rw [← stretch_assoc,← times_scale,stretch_assoc (rank _ _),← IU821FO.add_assoc,ps,← sp] at q
  exact ⟨plus m n,tll q (times_mono (ll (stretch_mono _ s) (clock_b u v _ _)) _)⟩

theorem leftSide (l : x 0 = 0) (h : Machine.Smallest (Cross x k t) i) :
    times (ev (x i)) (hi t) ≤ stretch (lo t) (plus (S i) k) := by
  rcases casesN i with rfl|⟨s,rfl⟩
  · rw [l,ev,p0,times_comm,times_zero]
    exact zle _
  have c : times (x (S s)) (hi t) ≤ stretch (lo t) (plus (S s) k) :=
    (total _ _).resolve_right (h.2 s (next _))
  rw [ev,add_times,sp,stretch_s]
  exact sum_mono c c

theorem parameter (l : x 0 = 0) (g : ev (x i) ≤ x (S i))
    (h : Machine.Smallest (Cross x k t) i) :
    fracP x k t i < fracQ x t i := by
  have c := h.1
  unfold Cross at c
  have r := cut_eq (leftSide l h)
  have s := congrArg (fun u => times u (hi t)) (cut_eq g)
  rw [add_times] at s
  rw [← r,← s] at c
  exact (total _ _).resolve_left (fun p => nlt (monoR _ p) c)

theorem exact_input (l : x 0 = 0) (h : Machine.Smallest (Cross x k t) i) :
    line x i (fracP x k t i) (fracQ x t i) =
      times (inc x i) (stretch (lo t) (plus (S i) k)) := by
  have e := cut_eq (leftSide l h)
  change plus _ (fracP x k t i) = _ at e
  rw [line,fracQ,← e,times_add,← mult_assoc,← mult_assoc,times_comm (ev (x i)) (inc x i)]

theorem evaluate (u : Computes (bit y) a) (v : Computes (bit y) b)
    (h : Name r b) (l : ∀ n, clock a b k n ≤ rank r (plus n k)) :
    ∃ e, (∀ t, (∃ w, Finite.Out y e t w) ↔ Below r t) ∧
    ∀ t w, Finite.Out y e t w ↔ ∃ i, Machine.Smallest (Cross (clock a b k) k t) i ∧
      answer (clock a b k) a k t i = w := by
  have c := clockPC u v (kon k) ident
  obtain ⟨e,g⟩ := query_partial (P:=Cross (clock a b k) k) (ans:=answer (clock a b k) a k)
    (checkCross c k) (answerPC c u k)
  refine ⟨e,fun t => ?_,g⟩
  rw [← cross_iff u.1 v.1 h l]
  constructor
  · rintro ⟨w,q⟩
    obtain ⟨i,u,_⟩ := (g t w).mp q
    exact ⟨i,u.1⟩
  intro q
  have m := min_spec (P:=Cross (clock a b k) k t)
    (testRow (T:=Cross (clock a b k) k) (checkCross c k) _) q
  exact ⟨_,(g _ _).mpr ⟨_,m,rfl⟩⟩

end FirstJump.Transfer.Internal
