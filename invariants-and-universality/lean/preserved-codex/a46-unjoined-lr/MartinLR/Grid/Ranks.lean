import MartinLR.Grid.Timing
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
variable {F : N M → N M → Prop}

theorem count_rows (u : SeqDef M F) (v : ∀ i w, F i w → Level n w) (m : N M) :
    count (Rows F m) ≤ sigma m (fun i => count (F i)) := by
  have w : Inside (fun i => count (F i)) := graph_exists (u.size (Num.norm (V.root M)))
  apply D.ind (r:=fun m => count (Rows F m) ≤ sigma m (fun i => count (F i))) _ _ _ m
  · let i := Num.norm (V.root M)
    exact (SeqDef.size (F:=Rows F) u.rows i).le (sigmaD i (FnV.fixed w))
  · rw [no_rows,sigma0 w];exact refl _
  intro i ih
  rw [sigmaS w]
  exact ll (rows_s u v _) (add_bound ih (refl _))

theorem square_sum (a : N M) :
    sigma (S a) (fun i => pow i * pow i) ≤ 2*pow a*pow a := by
  have u : Inside (fun i => pow i * pow i) :=
    graph_exists (timesD (powD (Num.norm (V.root M))) (powD (Num.norm (V.root M))))
  apply D.ind (r:=fun a => sigma (S a) (fun i => pow i * pow i) ≤ 2*pow a*pow a) _ _ _ a
  · let i := Num.norm (V.root M)
    exact (sigmaD i.s (FnV.fixed u)).le (timesD (timesD (Num.const _) (powD i)) (powD i))
  · rw [sigmaS u,sigma0 u]
    exact slack (pow (0:N M)*pow 0) (by rw [plus_eq];grind)
  intro i h
  rw [sigmaS u,plus_eq,twoS]
  exact ll (add_bound h (refl _)) (slack (2*pow i*pow i) (by grind))

/-- The allowed j at exponent i is 2^i. For i above the word length
    the row is empty. F is the completed union up to the right crossing.
    The bound uses one common denominator q for Q_n. -/
theorem rank_cap (u : SeqDef M F) (v : ∀ i w, F i w → Level n w)
    (d : 0 < q) (y : b ≤ q*pow a)
    (w : ∀ i, i ≤ a → q*count (F i) ≤ b*(pow i*pow i)) :
    count (Rows F (S a)) ≤ 2*pow a*pow a*pow a := by
  have h : Inside (fun i => count (F i)) := graph_exists (u.size (Num.norm (V.root M)))
  have j : Inside (fun i => pow i * pow i) :=
    graph_exists (timesD (powD (Num.norm (V.root M))) (powD (Num.norm (V.root M))))
  have s := sigma_mono (n:=S a) (fnProd (inside_const q) h) (fnProd (inside_const b) j)
    (fun i hi => w i (ltS.mp hi))
  rw [sum_lmul _ h,sum_lmul _ j] at s
  apply dropL d
  exact ll (mul_lle q (count_rows u v _)) (ll s (ll (mul_lle _ (square_sum a))
    (ll (mul_rle y _) (Or.inl (by grind)))))

def Clip (f : Fn M) (length H w : N M) :=
  ∃ i, i < length ∧ i < H ∧ f i = w

theorem retained {P : N M → Prop} (l : Lists P (count P) f) (h : count P ≤ a)
    (b : P x) : Clip f (count P) a x :=
  ⟨_,(l.recovers b).1,tll (l.recovers b).1 h,(l.recovers b).2⟩

theorem clipped_bound {P : N M → Prop} (u : Inside f) (l : Lists P n f)
    (v : ∀ w, P w → Level m w) (a : N M) : count (Clip f n a) ≤ a := by
  have d : LocalPred M (Clip f n a) := by
    intro Γ A I i
    let t := Num.norm (V.last A)
    exact D.exN ((t.lt (Num.const _)).and ((t.lt (Num.const _)).and
      (((FnV.fixed u).call t).eq i.up)))
  have c := finite_level (n:=m) d (fun _ ⟨i,h,_,e⟩ => v _ ((l.2 _).mpr ⟨i,h,e⟩))
  have w : ∀ x, Clip f n a x → index f n x < a ∧ f (index f n x) = x := by
    rintro x ⟨i,hi,g,rfl⟩
    have p := l.recovers (l.has hi)
    exact ⟨(l.1 _ _ p.1 hi p.2).symm ▸ g,p.2⟩
  have z : LocalPred M (fun _ => (0:N M) = 0) := fun _ => (Num.const _).eq (Num.const _)
  have y := c.le (tally_card (P:=fun _ => (0:N M) = 0) z a) (index_in u n) (fun _ h => ⟨rfl,(w _ h).1⟩)
    (fun _ _ p q e => (w _ p).2.symm.trans ((congrArg f e).trans (w _ q).2))
  rw [←tally_eq] at y
  simpa only [ite_true,show sigma a (fun _ => 1) = a from times_one _] using y

theorem true_word {v : N M} (u : SeqDef M F) (s : ∀ i w, F i w → Level n w)
    (d : 0 < q) (y : q * pow i + b ≤ q*pow a)
    (w : ∀ i, i ≤ a → q*count (F i) ≤ b*(pow i*pow i))
    (p : F i v) (l : Lists (Rows F (S a)) (count (Rows F (S a))) f) :
    Clip f (count (Rows F (S a))) (2*pow a*pow a*pow a) v := by
  have e := dropL d (ll (leP _ _) y)
  have k : i ≤ a := (total _ _).resolve_right fun r => nlt e (lpow r)
  exact retained l (rank_cap u s d (ll (leQ _ _) y) w) ⟨i,ltS.mpr k,p⟩
end Schedule

end MartinLR.Grid
