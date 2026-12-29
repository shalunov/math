import RR.ModelNoAtoms

/-! Support estimate for the clipped metric bump. At scale j a nonzero
weight requires coordinate d to differ by at most 2^(d+1-j).
The affine form in test i has slope of magnitude 2^(exponent i).
All comparisons below are integer comparisons after clearing powers
of two. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.OpenMass
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {B R Z U V W b Y : Real M} {e m n a t u v w l i j p : N M}

def weight (i p : N M) := plus (S (lo i)) (plus (Chart.exponent i) p)

/-- Test both directions via the two orientations of the signed forms.
If a/2^p is below the form at Z while d/2^p is above it at Y,
then (a-d)2^j is at most 2^(1+coordinate+exponent+p). -/
def Support (Z Y : Real M) (j : N M) :=
  ∀ i a d p, BoundAt Z i 1 a p → BoundAt Y i 0 d p →
    stretch a j ≤ plus (stretch d j) (pow (weight i p))

/-- A nonnegative dyadic amount u/2^n below the unclipped tent at every
coordinate and below the top of the clipped tent. -/
def UnderBump (Z Y : Real M) (j n u : N M) :=
  u < pow n ∧ ∀ i a d p, BoundAt Z i 1 a p → BoundAt Y i 0 d p →
    plus (stretch a (plus j n)) (stretch u (plus (lo i) (plus (Chart.exponent i) p))) <
      plus (stretch d (plus j n)) (pow (plus (weight i p) n))

theorem bump_support (b : UnderBump Z Y j n u) : Support Z Y j := by
  intro i a d p z y
  have h := b.2 _ _ _ _ z y
  apply cancel_stretch (n:=n)
  rw [stretch_add,← stretch_assoc a,← stretch_assoc d,
    show stretch (pow (weight i p)) n = pow (plus (weight i p) n) from
      (stretch_assoc 1 _ _).symm]
  exact ll (leP _ _) (.inr h)

theorem transfer (z : Coordinates Z) (y : Coordinates Y)
    (h : BoundAt Z i 1 1 p) (s : Support Z Y j) (k : weight i (S (S p)) ≤ j) :
    bit Y i = 1 := by
  apply Classical.byContradiction
  intro d
  have a := (y.locate i 0 1 (S (S p)) (next _)).resolve_left (fun t => d ((y.origin _ _).mp t))
  have u := s _ _ _ _ (z.shift _ _ _ _ h) a
  rw [shift_four] at u
  have w : plus (pow j) (pow j) < four (pow j) := by
    have t : 0 < ev (pow j) := tll (pow_pos _) (leP _ _)
    have g := strictR (ev (pow j)) t
    rw [p0] at g
    exact g
  exact nlt (ll u (monoR _ (pow_mono k))) w

theorem support_shrinks (z : Coordinates Z) (w : N M) (h : Shows w Z) :
    ∃ J, ∀ j, J ≤ j → ∀ Y : Real M, Coordinates Y → Support Z Y j → Shows w Y := by
  let P := fun i p => BoundAt Z (look w i) 1 1 p
  have d : SeqDef M P := by
    intro Γ A i p u v
    have a := (FnV.fixed (comparePC (M:=M) ((kon w).look ident.left)
      (kon 1) (kon 1) ident.right).1).call (u.cp v)
    simpa only [P,BoundAt,lo_cp,hi_cp] using (bitD (RV.const Z) a).eq (Num.const 1)
  obtain ⟨v,m⟩ := finite_witness d (lo w) (fun _ l => z.margin _ (h _ l))
  let f := fun i => weight (look w i) (S (S (look v i)))
  have b : Inside f := by
    let i := Num.norm (V.root M)
    have u := (Num.const w).look i
    exact graph_exists (u.lo.s.add (u.hi.hi.hi.lo.add ((Num.const v).look i).s.s))
  obtain ⟨J,t⟩ := finite_bound b (lo w)
  exact ⟨J,fun j a Y y u i l => transfer z y (m i l) u (ll (t _ l) a)⟩

theorem support_vanishes (cat : Catalog W U) (z : Coordinates Z)
    (samples : ∀ e, e < l → ∀ x, Coordinates (draw W e x))
    (high : ¬Below Z (law b U))
    (s : ∀ j e, e < l → ∀ x, OpenAt V (cp j e) x → Support Z (draw W e x) j) :
    Vanishes V l := by
  intro e h t
  obtain ⟨w,g,d⟩ := small_box cat z (samples _ h) high t
  obtain ⟨J,o⟩ := support_shrinks z w g
  exact ⟨J,fun j y => mono (U:=V) (u:=cp j e) (fun x v => (cat _ _ _).mpr
    (o j y _ (samples _ h x) (s _ _ h _ v))) d⟩

theorem bump_vanishes (cat : Catalog W U) (z : Coordinates Z)
    (samples : ∀ e, e < l → ∀ x, Coordinates (draw W e x))
    (r : Below R Z) (a : Below (law b U) B) (high : ¬Below R B)
    (s : ∀ j e, e < l → ∀ x, OpenAt V (cp j e) x → ∃ n u, UnderBump Z (draw W e x) j n u) :
    Vanishes V l := by
  apply support_vanishes cat z samples (b:=b) (fun u => high (through r (through u a)))
  intro j e h x v
  obtain ⟨_,_,t⟩ := s j e h x v
  exact bump_support t

end RR.Internal.OpenMass
