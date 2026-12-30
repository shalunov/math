import FirstJump.Transfer.Internal.Bad

/-! Comparing nodes and windows after refinement to a common internal mesh. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {a b f x : Fn M} {z : Real M} {i j k m n w : N M}

theorem scaled_le (k : N M) : stretch i k ≤ stretch j k ↔ i ≤ j :=
  ⟨cancel_stretch,stretch_mono _⟩

theorem cut_path (u : i ≤ j) (v : j ≤ n) :
    cut n i = plus (cut j i) (cut n j) := by
  apply cancel (a:=i)
  rw [cut_eq (ll u v),← IU821FO.add_assoc,cut_eq u,cut_eq v]

theorem refine_le (h : Inside x) (r : ∀ i, ev (x i) ≤ x (S i))
    (d : i ≤ j) (l : j ≤ n) :
    refineAt n i (x i) ≤ refineAt n j (x j) := by
  have c := rise_more h r i (cut j i)
  rw [cut_eq d] at c
  unfold refineAt
  rw [cut_path d l,stretch_assoc]
  exact stretch_mono _ c

theorem refine_slope (u : Computes f a) (v : Computes f b) (h : Name z a)
    (d : i ≤ j) (l : j ≤ n) (k : N M) :
    plus (refineAt n j (a j)) (refineAt n i (clock a b k i)) ≤
      plus (refineAt n i (a i)) (refineAt n j (clock a b k j)) := by
  have s := clock_slope u v h k i (cut j i)
  rw [cut_eq d,comm (clock a b k j)] at s
  have t := stretch_mono (cut n j) s
  rw [stretch_add,stretch_add,← stretch_assoc,← stretch_assoc,← cut_path d l] at t
  exact t

def inputAt (x : Fn M) (n i : N M) := refineAt n (lo i) (x (lo i))
def outputAt (a : Fn M) (n k i : N M) := stretch (inputAt a n i) k
def widthAt (n i : N M) := refineAt n (lo i) (hi i)

theorem inputIn (h : Inside x) (n : N M) : Inside (inputAt x n) :=
  refineIn n (ident (o:=x)).left.1 (compose h (ident (o:=x)).left.1)
theorem outputIn (h : Inside a) (n k : N M) : Inside (outputAt a n k) := wideIn (inputIn h _) _
theorem widthIn (n : N M) : Inside (widthAt n) :=
  refineIn n (ident (o:=fun _ => 0)).left.1 (ident (o:=fun _ => 0)).right.1

theorem aligned {p : N M → Prop} (u : Computes f a) (v : Computes f b)
    (h : Name z a) (l : ∀ i, p i → lo i ≤ n) (k : N M) :
    Ordered k (inputAt (clock a b k) n) (outputAt a n k) p := by
  intro i j s t e
  let X := inputAt (clock a b k) n
  let A := inputAt a n
  have c : A i ≤ A j ∧ plus (A j) (X i) ≤ plus (A i) (X j) := by
    rcases total (lo i) (lo j) with g|g
    · exact ⟨refine_le u.1 h.rise g (l j t),refine_slope u v h g (l j t) _⟩
    have q := le_of_lt g
    have d : A j ≤ A i := refine_le u.1 h.rise q (l i s)
    have r : plus (A i) (X j) ≤ plus (A j) (X i) := refine_slope u v h q (l i s) _
    change X i ≤ X j at e
    simp only [plus_eq] at r ⊢
    grind
  refine ⟨stretch_mono k c.1,?_⟩
  have w := stretch_mono k c.2
  rw [stretch_add,stretch_add] at w
  exact w

theorem refine_top (a : N M) (h : i ≤ n) :
    refineAt (plus n k) i a = stretch (refineAt n i a) k := by
  unfold refineAt
  rw [cut_path h (leP n k),Exit.cut_plus,stretch_assoc]

theorem refine_pair (a : N M) (h : i ≤ n) :
    refineAt (plus n k) (plus i k) a = refineAt n i a := by
  obtain ⟨r,rfl⟩ := apart h
  rw [IU821FO.add_assoc,comm r k,← IU821FO.add_assoc]
  unfold refineAt
  rw [Exit.cut_plus,Exit.cut_plus]

def depth (k i : N M) := plus (lo i) k
def source (x : Fn M) (k i : N M) := window (depth k i) (x (lo i)) (hi i)
def target (a : Fn M) (i : N M) := window (lo i) (a (lo i)) (hi i)
def valid (i : N M) := 0 < hi i
def shiftOpen (x a : Fn M) (k : N M) (U : Real M) :=
  moved k U (source x k) (target a) valid (depth k) hi

theorem sourceD (h : Inside x) (k : N M) : ChoiceDef M (source x k) :=
  windowD (ident.left.add (kon (o:=x) k)).1
    (compose h (ident (o:=x)).left.1) (ident (o:=x)).right.1

theorem targetD (h : Inside a) : ChoiceDef M (target a) :=
  windowD (ident (o:=a)).left.1 (compose h (ident (o:=a)).left.1) (ident (o:=a)).right.1

theorem source_refine (h : lo i ≤ n) (x : Fn M) (k : N M) (r : Real M) :
    source x k i r ↔ band (inputAt x n i) (widthAt n i) (rank r (plus n k)) := by
  unfold source depth inputAt widthAt
  rw [window_refine (monoL k h),refine_pair _ h,refine_pair _ h]

theorem target_refine (h : lo i ≤ n) (a : Fn M) (k : N M) (r : Real M) :
    target a i r ↔ band (outputAt a n k i) (wide k (widthAt n) i) (rank r (plus n k)) := by
  unfold target outputAt inputAt wide widthAt
  rw [window_refine (ll h (leP n k)),refine_top _ h,refine_top _ h]

theorem transport_pc {y U : Real M} (k : N M) (h : Stream y U)
    (u : Computes (bit y) a) (v : Computes (bit y) b) :
    ∃ V, Stream y V ∧ ∀ j r, OpenAt V j r ↔ shiftOpen (clock a b k) a k U j r := by
  have c := clockPC u v (kon k) ident.left
  have t : Computes (bit y) (depth k) := ident.left.add (kon k)
  exact moved_stream (A:=source (clock a b k) k) (B:=target a) (P:=valid) k h
    (fun _ => windowR _ _ _) (fun _ => windowL _ _ _) (fun _ => windowL _ _ _)
    t ident.right ident.left (Check.lt (kon 0) ident.right)
    (windowPC t c ident.right) (windowPC ident.left (u.ap ident.left) ident.right)

end FirstJump.Transfer.Internal
