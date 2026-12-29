import RR.ModelEvidence
import RR.ModelVerify
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

/-- The selector reads a row and a finite prefix of the source. All rows
share a single actual list, before either endpoint is supplied. -/
def feasible (s : Fn M) (i j w t : N M) :=
  lo t ≤ lo w ∧ Verified (sample w) t ∧ Row t (s (cp i w)) (lo j) (hi j)

def compiled (s : Fn M) (u : Computes (Null M) s) : Op M where
  live q := feasible s (lo (lo q)) (hi (lo q)) (lo (hi q)) (hi (hi q))
  need q := needs (lo (hi q))
  test := (Check.le ident.right.right.left ident.right.left.left).both
    ((sampleVerified ident.right.left ident.right.right).both
      (rowPC ident.right.right (u.ap (ident.left.left.pair ident.right.left))
        ident.left.right.left ident.left.right.right))
  asks := needs_pc ident.right.left

/-- The prefix length must be respected even on false candidate
certificates. This version enforces that bound in the list itself. -/
def guarded (m : N M) (s : Fn M) (u : Computes (Null M) s) : Op M where
  live q := m ≤ lo (lo (hi q)) ∧ (compiled s u).live q
  need := (compiled s u).need
  test := (Check.le (kon m) ident.right.left.left).both (compiled s u).test
  asks := (compiled s u).asks

theorem guarded_spec {s : Fn M} (u : Computes (Null M) s) (m i j : N M) (x : Real M) :
    bit (applyAt (guarded m s u) i (graph x)) j = 1 ↔ ∃ w t, m ≤ lo w ∧
      feasible s i j w t ∧ Agree x (sample w) (lo w) := by
  rw [apply_bit,run_spec]
  simp only [Hits,Fires,guarded,compiled,lo_cp,hi_cp,needs_iff]
  constructor
  · rintro ⟨q,⟨l,r⟩,d⟩
    exact ⟨lo q,hi q,l,r,d⟩
  rintro ⟨w,t,l,r,d⟩
  exact ⟨cp w t,by simp only [lo_cp,hi_cp]; exact ⟨⟨l,r⟩,d⟩⟩

theorem guarded_exact {s : Fn M} (u : Computes (Null M) s)
    (v : ∀ w, m ≤ lo w → Agree x (sample w) (lo w) → s (cp i w) = e)
    (p : Implements x e (bit y)) :
    applyAt (guarded m s u) i (graph x) = graph y := by
  apply Real.by_mem
  intro j
  rw [← bit_one,← bit_one,guarded_spec,graph_spec,← p]
  constructor
  · rintro ⟨w,t,l,⟨b,h,r⟩,q⟩
    rw [v w l q] at r
    exact ⟨t,verified_local (fun a z => (q a (tll z b)).symm) h,r⟩
  rintro ⟨t,h,r⟩
  let w := Cyl x (plus m (lo t))
  have l : m ≤ lo w := by rw [show lo w = _ from lo_tab _ _];exact leP _ _
  have b : lo t ≤ lo w := by rw [show lo w = _ from lo_tab _ _];exact leQ _ _
  have a := level_sample w x (level_real _ _)
  refine ⟨w,t,l,⟨b,verified_local (a.mono b) h,?_⟩,a⟩
  rw [v w l a]; exact r

theorem below_graph (h : TLe y x) : Below (graph y) (graph x) := by
  obtain ⟨e,v⟩ := Finite.compile h
  exact ⟨column (guarded 0 _ (kon e)) 0,
    (column_eq _ _ _).trans (guarded_exact (kon e) (fun _ _ _ => rfl) v)⟩

end Listing
end RR.Internal
