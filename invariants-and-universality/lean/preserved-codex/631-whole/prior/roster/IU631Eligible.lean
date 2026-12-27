import IU631Witness
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
namespace Iso
open IU631 (retain)
variable {κ : Ordinal.{0}} {b : Tag κ → ℕ} {h : κ.toZFSet ∈ L}

/-- The countably keyed deletion proof gives a full subset of the eligible tags.
Keep every eligible tag by moving exactly the forward orbits starting outside
the eligible part. The orbit predicate is formed internally. -/
theorem allEligible (hb : IU823.Num (K Z h) b)
    (unc : IU631.UncountableIn (K Z h))
    {S : Set (Tag κ)} (hs : IU631.Full (K Z h) S) :
    IU631.Full (K Z h) (retain b S) := by
  obtain ⟨dt,dk⟩ := IU631.retainD hb hs
  obtain ⟨_,sub,⟨e,v,inj,rfl⟩⟩ := IU631.discardSmall unc hs dt dk IU631.lostKey
  let K₀ := K Z h
  let T := retain b S
  let orbit (a : Tag κ) (n : ℕ) := Nat.rec (motive:=fun _ => Tag κ) a (fun _ => e) n
  let P (x) := ∃ a, a ∉ T ∧ ∃ n, orbit a n = x
  have dp : IU823.D K₀ P := by
    let D := K₀.prod K₀
    let A := D.prod (IU823.N Z)
    have it : IU823.V A (fun x => K₀.c (orbit x.1.2 x.2)) :=
      IU823.V.iter (b:=fun x => x.1.2) (s:=fun _ _ => e) K₀ (IU631.ki Z h)
        (IU823.Num.last D) ((IU823.V.snd K₀ K₀).up _)
        (v.comp (r:=Prod.snd) (IU823.V.snd _ _))
    have eq := (it.eq ((IU823.V.fst K₀ K₀).up _)).congr
      (q:=fun x => orbit x.1.2 x.2 = x.1.1) (fun _ => (IU631.ki Z h).eq_iff)
    exact IU823.D.some K₀ ((dt.not.comp (r:=Prod.snd) (IU823.V.snd _ _)).and
      (IU823.D.some (IU823.N Z) eq))
  have closed (x) (hx : P x) : P (e x) := by
    obtain ⟨a,u,n,rfl⟩ := hx
    exact ⟨a,u,n+1,rfl⟩
  let f := fun x => if P x then e x else x
  refine ⟨f,IU631.vIf (B:=K₀) (f:=e) (g:=id) dp v (IU823.V.self K₀),?_,?_⟩
  · intro x y eq
    unfold f at eq
    split_ifs at eq with hx hy hy
    · exact inj eq
    · exact (hy (eq ▸ closed x hx)).elim
    · exact (hx (eq.symm ▸ closed y hy)).elim
    · exact eq
  · ext x
    constructor
    · rintro ⟨a,rfl⟩
      unfold f
      split
      · exact sub ⟨a,rfl⟩
      · rename_i u
        exact Classical.byContradiction (fun k => u ⟨a,k,0,rfl⟩)
    · intro hx
      by_cases u : P x
      · obtain ⟨a,k,n,rfl⟩ := u
        cases n with
        | zero => exact (k hx).elim
        | succ n =>
          exact ⟨orbit a n,ite_eq_left (show P (orbit a n) from ⟨a,k,n,rfl⟩)⟩
      · exact ⟨x,ite_eq_right u⟩

end Iso
end IU631FO
