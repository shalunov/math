import MartinLR.Weighted.Program
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
variable {F L : Table M} {e : N M}

theorem Family.rowIn (f : Family F) (i : N M) : Inside (F i) :=
  graph_exists (f (Num.const _) (Num.norm (V.root M)))
theorem Family.flip (f : Family F) : Family (fun i j => F j i) := fun i j => f j i

theorem swap_sum (f : Family F) (h t : N M) :
    sigma h (fun i => sigma t (F i)) = sigma t (fun j => sigma h (fun i => F i j)) := by
  have b (n : N M) : Inside (fun i => sigma n (F i)) := Family.sums (Family.flip f) n
  apply D.ind (r:=fun k => sigma h (fun i => sigma k (F i)) =
    sigma k (fun j => sigma h (fun i => F i j))) _ _ _ t
  · let k := Num.norm (V.root M)
    exact (sigmaD (F:=fun z i => sigma (asN M z) (F i)) (Num.const _)
      (sigmaD (A:=(base M).up) (F:=fun z => F (asN M z.2)) k.up (f (Num.norm (V.last (base M))).up (Num.norm (V.last _))))).eq
        (sigmaD k (FnV.fixed (f.sums _)))
  · rw [sigma0 (f.sums h)]
    simp only [sigma0 (f.rowIn _)]
    exact times_zero _
  intro j ih
  rw [sigmaS (f.sums h)]
  simp only [sigmaS (f.rowIn _)]
  rw [sigma_add (b j) (f.col j),ih]

/-- Program e has mixture weight 2^(-e-1). Stage t spends exactly the
available dyadic precision on every active component. -/
def layer (X : Real M) (t n e : N M) := bank X e n (IU823FO.cut t (S e))
def universal (X : Real M) (n t : N M) := sigma t (layer X t n)

theorem layerPC (v : Computes (bit X) a) (n : Computes (bit X) b) (e : Computes (bit X) c) :
    Computes (bit X) (fun i => layer X (a i) (b i) (c i)) :=
  bankPC e n (v.cut e.succ)
theorem layerDef (X : Real M) (t : N M) : Family (layer X t) := by
  intro Γ A I J p q
  simpa only [lo_cp,hi_cp] using (FnV.fixed
    (layerPC (X:=X) (kon t) ident.left ident.right).1).call (p.cp q)
theorem uniPC (X : Real M) : Effective X (universal X) :=
  sigmaPC (F:=fun i => layer X (hi i) (lo i)) ident.right
    (layerPC ident.left.right ident.left.left ident.right)

def geometric (t e : N M) := pow (IU823FO.cut t (S e))

theorem geomIn (t : N M) : Inside (geometric t) :=
  graph_exists (powD ((Num.const _).cut (Num.norm (V.root M)).s))

theorem cutUp (e : n < t) : IU823FO.cut (S t) (S n) = S (IU823FO.cut t (S n)) := by
  obtain ⟨r,h⟩ := apart (Sle.mpr e)
  rw [h,←ps,cut_plus,cut_plus]

theorem geometric_sum (t : N M) : S (sigma t (geometric t)) = pow t := by
  apply D.ind (r:=fun k => S (sigma k (geometric k)) = pow k) _ _ _ t
  · let i := Num.norm (V.root M)
    exact (sigmaD (F:=fun z => geometric (asN M z)) i
      (powD (i.up.cut (Num.norm (V.last _)).s))).s.eq (powD i)
  · rw [sigma0 (geomIn _),pow,stretch_zero]
    rfl
  intro k h
  have e : sigma k (geometric (S k)) = plus (sigma k (geometric k)) (sigma k (geometric k)) := by
    rw [←sigma_add (geomIn _) (geomIn _)]
    apply sigma_eq (geomIn _) (inside_add (geomIn _) (geomIn _))
    intro i l
    rw [geometric,cutUp l,pow,stretch_s]
    rfl
  have l : geometric (S k) k = 1 := by rw [geometric,(cut_le _ _).mpr (refl _),pow,stretch_zero]
  rw [sigmaS (geomIn _),e,l,plus_one,pow,stretch_s]
  rw [←show S (sigma k (geometric k)) = stretch 1 k from h,sp,ps]

theorem uni_bound (X : Real M) (h t : N M) :
    sigma h (fun n => universal X n t) ≤ pow t := by
  unfold universal
  rw [swap_sum (layerDef X t)]
  apply ll (sigma_mono (Family.sums (layerDef X t) h) (geomIn t)
    (fun i _ => bank_bound X i h _))
  rw [←geometric_sum]
  exact .inr (next _)

theorem uni_step (X : Real M) (n t : N M) :
    ev (universal X n t) ≤ universal X n (S t) := by
  have a := Family.rowIn (layerDef X t) n
  have b := Family.rowIn (layerDef X (S t)) n
  rw [ev,universal,universal,←sigma_add a a]
  apply ll _ (sigma_grow b (.inr (next _)))
  apply sigma_mono (inside_add a a) b
  intro i l
  rw [layer,layer,cutUp l]
  exact bank_step X i n _

theorem uni_semi (X : Real M) : Semimeasure X (universal X) :=
  ⟨uniPC X,fun _ => sigma0 (Family.rowIn (layerDef X _) _),uni_step X,uni_bound X⟩

theorem component (X : Real M) (n e s : N M) :
    bank X e n s ≤ universal X n (plus (S e) s) := by
  have w := summand (Family.rowIn (layerDef X (plus (S e) s)) n)
    (tll (next e) (leP _ s))
  unfold layer at w
  rw [cut_plus] at w
  exact w

end MartinLR.Weighted
