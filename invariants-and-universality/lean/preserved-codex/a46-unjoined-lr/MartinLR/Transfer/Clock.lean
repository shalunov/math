import MartinLR.Transfer.Quantile
import MartinLR.Transfer.Defects

/-! A single x'-computable cutoff for all threshold changes. Mesh
3n allows the 2^n union and leaves a 2^(-2n) budget. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Settling
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

variable {q k u : N M}

def ready (x : Real M) (n s : N M) :=
  n≤s ∧ ∀ i, i<pow n → fixed x n i (plus (ev n) n) s

theorem boundAll (x : Real M) (n q i : N M) :
    ∃ s, n≤s ∧ ∀ j, j<i → fixed x n j q s := by
  apply D.ind (r:=fun i => ∃ s, n≤s ∧ ∀ j, j<i → fixed x n j q s) _ _ _ i
  · let e := Num.norm (V.root M)
    let l := Num.norm (V.last (base M))
    let j := Num.norm (V.last (base M).up)
    have h := (fixedPC x (kon n) ident.left (kon q) ident.right).localPred (j.cp l.up)
    simp only [lo_cp,hi_cp] at h
    exact D.exN (((Num.const _).le l).and (D.allN ((j.lt e.up.up).imp h)))
  · exact ⟨n,refl _,fun j v => (lt0 _ v).elim⟩
  intro j h
  obtain ⟨s,p,f⟩ := h
  obtain ⟨t,_,r⟩ := exists_fixed x n j q
  refine ⟨plus s t,ll p (leP _ _),fun i l => ?_⟩
  rcases ltS.mp l with rfl|g
  · exact fixed_up r (leQ _ _)
  exact fixed_up (f _ g) (leP _ _)

theorem clock (x : Real M) :
    ∃ k : Fn M, Computes (bit (jump x)) k ∧ ∀ n, ready x n (k n) := by
  apply choose_check (P:=ready x)
  · apply (Check.le ident.left ident.right).both
    apply checkEvery _ (shiftPC (kon (1:N M)) ident.left)
    exact fixedPC x ident.left.left ident.right
      ((ident.left.left.add ident.left.left).add ident.left.left) ident.left.right
  exact fun n => boundAll x n (plus (ev n) n) (pow n)

def drift (x : Real M) (n i s t : N M) (r : Real M) :=
  Cross x n i t r ∧ ¬Cross x n i s r

theorem driftR (x : Real M) (n i s t) : Region M (drift x n i s t) :=
  fun r => (crossR _ _ _ _ r).and (crossR _ _ _ _ r).neg

theorem driftL (x : Real M) (n i) (l : s≤t) : Local t (drift x n i s t) :=
  fun _ _ h g => ⟨steady _ _ _ _ _ _ h g.1,(steady _ _ _ _).neg _ _ (h.mono l) g.2⟩

theorem drift_eq (x : Real M) (i) (a : n≤s) (l : s≤t) :
    observed x n i t=plus (size (Cross x n i s) t) (size (drift x n i s t) t) := by
  apply size_add (crossR _ _ _ _) (driftR _ _ _ _ _) (fun _ _ h => steady _ _ _ _ _ _ (h.mono l))
    (fun _ v w => w.2 v)
  intro r
  exact ⟨fun y => or_iff_not_imp_left.mpr fun v => ⟨y,v⟩,
    fun y => y.elim (up _ _ _ _ _ a l _) And.left⟩

theorem drift_cost (a : n≤s) (l : s≤t) (e : fixed x n i q s) :
    Thin (drift x n i s t) q := by
  apply RR.Internal.Reading.clopen_thin (driftR _ _ _ _ _) (driftL _ _ _ l)
  obtain ⟨k,b,z⟩ := peak x n i q
  have c := e k (ltS.mpr (within b.choose_spec)) b
  have g : stretch k t ≤ stretch (size (Cross x n i s) t) q := by
    obtain ⟨u,rfl⟩ := apart l
    rw [size_scale (crossR _ _ _ _) (steady _ _ _ _),stretch_assoc,stretch_swap _ u]
    exact stretch_mono _ c.2
  apply (total _ _).resolve_right
  intro v
  apply nlt (z (S k) ⟨t,ll a l,?_⟩) (next _)
  rw [drift_eq _ _ a l,stretch_add,
    show S k=plus k 1 from (plus_one _).symm,stretch_add]
  exact sum_mono g (le_of_lt v)

end Settling
end MartinLR.Transfer

