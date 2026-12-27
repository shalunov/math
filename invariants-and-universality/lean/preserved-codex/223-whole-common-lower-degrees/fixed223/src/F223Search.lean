import F223Recurse
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}

theorem holds_test (h : TLe x z₀) (t : N M) (g : Computes (bit z₀) p) :
    Tests (bit z₀) (fun i => Holds x t (p i)) := by
  unfold Holds InCyl
  apply Tests.and
  · vt223
  apply Tests.allBelow
  · apply Tests.eq
    · exact h.ap Computes.ident.right
    vt223
  vt223

def Trial (B m Q : N M) (x : Real M) (T : N M) (y : Real M) (U z : N M) :=
  let w := lo (hi (hi z))
  let j := hi (hi (hi z))
  Chart B m Q (lo (hi z)) w ∧ Mark w j ∧ lo j = lo z ∧
    Holds x T (lo (hi j)) ∧ Holds y U (hi (hi j))

theorem trial_test (B m Q : N M) (T U : N M) (h : TLe x z₀) (g : TLe y z₀) :
    Tests (bit z₀) (Trial B m Q x T y U) := by
  unfold Trial Mark
  apply Tests.and
  · apply chart_test <;> vt223
  apply Tests.and
  · vt223
  apply Tests.and
  · vt223
  apply Tests.and
  · apply holds_test h <;> vt223
  apply holds_test g <;> vt223

theorem trial_iff :
    (∃ c, Trial B m Q x T y U (cp n (cp v₀ c))) ↔ Returns B m Q x T y U n v₀ := by
  simp only [Trial,lo_cp,hi_cp,Returns]
  exact ⟨fun ⟨c,g⟩ => ⟨_,_,g⟩,fun ⟨a,b,g⟩ => ⟨cp a b,by simpa only [lo_cp,hi_cp] using g⟩⟩

/-- Search uses one numerical predicate for every requested depth.
Both input oracles may be supplied from just one degree. -/
theorem recursive_readout {r : Real M} (h : TLe x z₀) (g : TLe y z₀)
    (e : ∀ n, ExactBit B m Q x T y U n (bit r n)) : TLe r z₀ := by
  let P := Trial B m Q x T y U
  have t := trial_test B m Q T U h g
  let E := fun i j => P (cp i j)
  have small (n : N M) : Smallest (E n) (minim (E n)) := by
    obtain ⟨w,u⟩ := trial_iff.mpr ((e n _).mpr rfl)
    exact min_spec (P:=E n) (fun j => tests_definable t ((Num.const n).cp j))
      ⟨cp (bit r n) w,u⟩
  have k : Computes (bit z₀) (fun n => minim (E n)) := by
    apply Computes.search t
    intro i
    exact ⟨ite_eq_left (small i).1,fun j hj => (ite_eq_right ((small i).2 j hj)) ▸ nz⟩
  apply k.left.cong
  intro i
  have d : Trial B m Q x T y U (cp i (minim (E i))) := (small i).1
  simp only [Trial,lo_cp,hi_cp] at d
  exact (e i _).mp ⟨_,_,d⟩

theorem returnsD {l h n v : Γ → N M} {r s : Γ → Real M}
    (B m Q : N M) (hr : RV A r) (hl : Num A l) (hs : RV A s) (hh : Num A h)
    (hn : Num A n) (hv : Num A v) :
    D A (fun a => Returns B m Q (r a) (l a) (s a) (h a) (n a) (v a)) := by
  unfold Returns Holds
  apply D.exN; apply D.exN
  let w := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (chartD B m Q hv.up.up w).and ((markD w j).and
    ((j.lo.eq hn.up.up).and (((j.hi.lo.lo.eq hl.up.up).and (inCylD hr.up.up j.hi.lo.hi)).and
      ((j.hi.hi.lo.eq hh.up.up).and (inCylD hs.up.up j.hi.hi.hi)))))

theorem exactD {l h n v : Γ → N M} {r s : Γ → Real M}
    (B m Q : N M) (hr : RV A r) (hl : Num A l) (hs : RV A s) (hh : Num A h)
    (hn : Num A n) (hv : Num A v) :
    D A (fun a => ExactBit B m Q (r a) (l a) (s a) (h a) (n a) (v a)) := by
  unfold ExactBit
  apply D.allN
  let b := Num.norm (V.last A)
  exact (returnsD B m Q hr.up hl.up hs.up hh.up hn.up b).iff (b.eq hv.up)

end IU223FO.Fixed
