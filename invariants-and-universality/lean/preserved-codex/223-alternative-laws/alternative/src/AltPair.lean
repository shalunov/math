import AltProduct

/-! Direct finite substitution. No presentation of either original output
by a selected representative is needed here. -/
open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal
noncomputable section
namespace IU223.Alt

set_option maxHeartbeats 200000
set_option maxRecDepth 1000
variable {M : U} {Z : TransitiveZF M} {α : Type*} {A : Box Z α}
variable {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}


def lawEq (u v : Observation Z) := ∀ b ∈ M,
  mass (fun x => u.val x ∈ b) = mass (fun x => v.val x ∈ b)

theorem same_full (B : BorelAccuracy Z) {u v : Observation Z} (h : lawEq u v)
    {q : U → Prop} (d : D (degrees Z) (fun x => q (deg M x.val))) :
    (Full fun x => q (u.val x)) ↔ Full fun x => q (v.val x) := by
  obtain ⟨b,hb,t⟩ := d.not
  have f (w : Observation Z) : Full (fun x => q (w.val x)) ↔ mass (fun x => w.val x ∈ b) = 0 := by
    rw [mass_null B (w.coded.mem (V.const hb))]
    have k : ∀ x, (¬ w.val x ∈ b) = q (w.val x) := by
      intro x
      obtain ⟨y,e⟩ := w.degree x
      rw [e]
      exact propext (Iff.trans (not_congr (t y)) not_not)
    simp only [k]
  rw [f u,f v,h b hb]

theorem one_factor (H : InternalProbability Z) (B : BorelAccuracy Z)
    {u v : Observation Z} (e : lawEq u v) {i j : ℕ} (ne : i ≠ j)
    {p : U → R M → Prop} (d : D ((degrees Z).prod (Re Z)) (fun a => p (deg M a.1.val) a.2)) :
    (Full fun z => p (u.val (row Z i z)) (row Z j z)) ↔
    (Full fun z => p (v.val (row Z i z)) (row Z j z)) := by
  have l (w : Observation Z) :
      (Full fun x => Full fun y => p (w.val x) y) ↔
      Full fun z => p (w.val (row Z i z)) (row Z j z) := by
    choose k hk using w.degree
    have m : V (Re Z) (fun x => (degrees Z).c (k x)) := w.coded.congr hk
    exact H.fubini (p:=fun a => p (w.val a.1) a.2)
      ((d.comp (B:=(Re Z).prod (Re Z)) (r:=fun a => (k a.1,a.2))
        ((m.up (Re Z)).pairing (V.snd _ _))).congr fun a =>
          iff_of_eq (congrArg (fun t => p t a.2) (hk _).symm)) i j ne
  rw [← l u,← l v]
  exact same_full B e (q:=fun t => Full fun y => p t y) (H.rules.sections d)

def together (u v : Observation Z) (b : U) (z : R M) :=
  pair (u.val (row Z 0 z)) (v.val (row Z 1 z)) ∈ b

theorem dtogether (u v : Observation Z) {b : U} (hb : b ∈ M) :
    D (Re Z) (together u v b) := by
  have d (n : ℕ) : V (Re Z) (fun z => real (row Z n z).val) :=
    vrow (x:=fun z : R M => z.val) (V.self _) (Num.const _)
  exact ((u.coded.comp (r:=row Z 0) (d 0)).pairing (v.coded.comp (r:=row Z 1) (d 1))).mem
    (V.const hb)

theorem pair_sub (H : InternalProbability Z) (B : BorelAccuracy Z)
    {u v l r : Observation Z} (e : lawEq u l) (f : lawEq v r) {b : U} (hb : b ∈ M) :
    (Full (together u v b) ↔ Full (together l r b)) ∧
    ((Full fun x => ¬ together u v b x) ↔ Full fun x => ¬ together l r b x) := by
  have p := ((V.fst (degrees Z) (Re Z)).pairing
    (v.coded.comp (B:=(degrees Z).prod (Re Z)) (r:=Prod.snd) (V.snd _ _))).mem (V.const hb)
  have q := ((l.coded.comp (B:=(degrees Z).prod (Re Z)) (r:=Prod.snd)
    (V.snd _ _)).pairing (V.fst (degrees Z) (Re Z))).mem (V.const hb)
  exact ⟨(one_factor H B e (i:=0) (j:=1) (by decide) (p:=fun t x => pair t (v.val x) ∈ b) p).trans
    (one_factor H B f (i:=1) (j:=0) (by decide) (p:=fun t x => pair (l.val x) t ∈ b) q),
    (one_factor H B e (i:=0) (j:=1) (by decide) (p:=fun t x => ¬ pair t (v.val x) ∈ b) p.not).trans
    (one_factor H B f (i:=1) (j:=0) (by decide) (p:=fun t x => ¬ pair (l.val x) t ∈ b) q.not)⟩

variable {a : Base L} {F : Family L K}

theorem pair_comparison (H : InternalProbability Z) (B : BorelAccuracy Z)
    {j k : J} {l r : Observation Z} (e : lawEq (observe a F j) l) (f : lawEq (observe a F k) r)
    {b : U} (hb : b ∈ M) :
    mass (together (observe a F j) (observe a F k) b) = mass (together l r b) := by
  have t : Stable (together (observe a F j) (observe a F k) b) := by
    intro x y h
    have v (i : J) (n : ℕ) := tail_out a F i (x:=row Z n x) (y:=row Z n y)
      (tail_row (x:=x) (y:=y) h n)
    exact iff_of_eq (congrArg (fun w => w ∈ b) (congrArg₂ pair (v j 0) (v k 1)))
  obtain ⟨h,m⟩ := pair_sub H B e f hb
  rcases mass_zero_one B (dtogether _ _ hb) t with ⟨_,n⟩|⟨_,n⟩
  · exact mass_congr_full Z ((n.both Z (m.mp n)).mono fun _ w => iff_of_false w.1 w.2)
  · exact mass_congr_full Z ((n.both Z (h.mp n)).mono fun _ w => iff_of_true w.1 w.2)

def pairWith (a : Base L) (F : Family L K) (j k : J) (l r : Observation Z) :=
  ∀ b ∈ M, mass (fun x => pair (out a F j x) (out a F k x) ∈ b) = mass (together l r b)

theorem pair_with_iff (H : InternalProbability Z) (B : BorelAccuracy Z)
    {j k : J} {l r : Observation Z} (e : lawEq (observe a F j) l) (f : lawEq (observe a F k) r) :
    pairWith a F j k l r ↔ PairLaw a F j k := by
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  rw [← pair_comparison H B e f hb]
  rfl

end IU223.Alt
