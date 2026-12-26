import IU641Palette
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open InvariantsUniversality.Chapter6
namespace Bands
variable {k n b i j l w z : N M}
variable {R B F x y : M.obj}


theorem agreeBit (R B : M.obj) (z i j : N M)
    (e : lo z ≤ i → (digit M x (lo z) (col z) ↔ digit M y (lo z) (col z))) :
    pattern R B x z i j ↔ pattern R B y z i j := by
  unfold pattern
  rcases split_lt i (lo z) with a|a
  · have b : ¬ (i = lo z ∧ j = val M B z) := fun h => ne_of_lt a h.1
    simp only [ite_eq_right b,slot,a,or_true,ite_true]
  · have b : side x z = side y z := by unfold side; rw [e a]
    rw [b,e a]

theorem Reader.triangular (r : Reader M R B F) (hx : M.mem x (grid M)) (hy : M.mem y (grid M))
    (i : N M) (h : ∀ k : N M, k ≤ i → E0 M (read M x k.v) (read M y k.v)) :
    E0 M (read M (read M F x) i.v) (read M (read M F y) i.v) := by
  let p (k b : N M) := ∀ n, b ≤ n → (digit M x k n ↔ digit M y k n)
  obtain ⟨l,u⟩ := boundN (p:=p) (by intro Δ C k b a c; unfold p digit; fo)
    (S i) (fun k a => h _ (ltS.mp a))
  let m := cp i (cp l l)
  refine ⟨val M B (S m),?_⟩
  intro j hj
  obtain ⟨z,c⟩ := r.cover i j
  apply (r.bit _ hx _ _ _ c).trans
  refine Iff.trans (agreeBit R B z i j ?_) (r.bit _ hy _ _ _ c).symm
  intro k
  obtain ⟨b,blo,t⟩ := u _ (ltS.mpr k)
  apply t
  apply ll blo
  apply (total _ _).resolve_right
  intro small
  have low : z ≤ m := ll (col_bound _) (InternalJ.cp_mono k
    (InternalJ.cp_mono (le_of_lt small) (le_of_lt small)))
  exact nlt (ll (bmono r.grow (monoS low)) hj) c.2.2

theorem Reader.continuous (r : Reader M R B F) : ContinuousOnGrid M F := by
  intro x hx n
  refine ⟨S (plus n n),?_⟩
  intro y hy c i j hi hj
  obtain ⟨z,b⟩ := r.cover i j
  have u : z < n := tll (llt (r.large z) (b.1.elim (fun a => llt a hi)
    (fun a => llt a hj))) (refl _)
  apply (r.bit _ hx _ _ _ b).trans
  refine Iff.trans (agreeBit R B z i j ?_) (r.bit _ hy _ _ _ b).symm
  intro _
  have h : IU823FO.hi z ≤ n := by
    obtain ⟨s,t,rfl⟩ := cp_onto z
    rw [hi_cp]
    exact le_of_lt (llt (cpR _ _) u)
  have d : IU823FO.hi (IU823FO.hi z) ≤ n := by
    have hr (q : N M) : IU823FO.hi q ≤ q := by
      obtain ⟨s,t,rfl⟩ := cp_onto q
      rw [hi_cp]; exact cpR _ _
    exact ll (hr _) h
  exact c _ _ (ltS.mpr (ll (le_of_lt (llt (row_le _) u)) (leP _ _)))
    (ltS.mpr (ll (monoL _ (ll (row_le _) h)) (monoR _ d)))

theorem chooseSide (s : Splits M x y k) (t : N M) :
    ∃ z, lo z = k ∧ lo (param z) = t ∧ side x z = 0 ∧ side y z = 1 := by
  obtain ⟨n,hn,e⟩ := s (plus (cp t 0) (cp t 1))
  let o : N M := if digit M x k n then 0 else 1
  have h : cp t o ≤ n := by
    unfold o
    split
    · exact ll (leP _ _) hn
    · exact ll (leQ _ _) hn
  obtain ⟨d,hd⟩ := decom h
  let z := cp k (cp (cp t o) d)
  have a : lo z = k := lo_cp _ _
  have b : param z = cp t o := by unfold param z; rw [hi_cp,lo_cp]
  have c : col z = n := by rw [col,b,show hi z = cp (cp t o) d from hi_cp _ _,hi_cp,← hd]
  refine ⟨z,a,by rw [b,lo_cp],?_⟩
  change ¬ (digit M x k n ↔ digit M y k n) at e
  have g : digit M x k n ↔ o = 0 := by
    unfold o
    by_cases q : digit M x k n <;> simp [q,nz]
  unfold side
  rw [a,b,hi_cp,c,ite_eq_left g,ite_eq_right (fun u => e (g.trans u.symm))]
  exact ⟨rfl,rfl⟩

end Bands
end IU641.FO
