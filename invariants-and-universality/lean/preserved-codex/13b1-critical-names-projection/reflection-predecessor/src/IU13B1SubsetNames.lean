import IU13B1SmallBound

/-! Every new subset of a ground set has a ground incidence relation on
the product with the actual small forcing carrier. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G) {k : M.obj}

theorem subset_name (e : Inclusion M (extension A g)) (same : ∀ x, e.j x = check A g x)
    {a I : M.obj} (prod : M.Product a A.carrier I)
    (Y : (extension A g).obj) :
    ∃ N, M.mem N (M.power I) ∧ ∀ x, M.mem x a →
      ((extension A g).mem (e.j x) Y ↔ ∃ p ∈ G, M.atPair N x p) := by
  let E := extension A g
  obtain ⟨R,r⟩ := E.relate (e.j M.omega) (e.j a) (E.env Y)
    (fun s => E.mem (s 1) (s 2)) (by int16410)
  change E.Rel (e.j M.omega) (e.j a) R (fun _ z => E.mem z Y) at r
  obtain ⟨_,_,D,d⟩ := MeasureRows.rows A g R M.omega a
  obtain ⟨N,t⟩ := M.relate a A.carrier (push M.empty (M.env D))
    (fun s => ∃ w, w = M.ordered (s 2) (s 1) ∧ M.atPair (s 3) w (s 0)) (by int16410)
  change M.Rel a A.carrier N (fun x p => ∃ w, w = M.ordered M.empty p ∧ M.atPair D w x) at t
  refine ⟨N,(M.laws.power_spec _ _).mpr (fun _ h => (prod _).mpr (t.1 _ h)),?_⟩
  intro x hx
  have z := M.laws.infinity.1.1
  have j := d _ z _ hx
  rw [← same,← same] at j
  apply Iff.trans ((r.2 _ _ ((e.mem _ _).mpr z) ((e.mem _ _).mpr hx)).symm.trans j)
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  rw [t.2 _ _ hx ((A.valid p).mpr (g.valid _ hp))]
  exact ⟨fun b => ⟨_,rfl,b⟩,fun ⟨_,w,b⟩ => w ▸ b⟩

end IU13B1.Large
