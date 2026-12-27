import IU631AThin
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


theorem anchors (k : N M) (h : full M.mem B (quot M)) : ∃ X, Size k B X := by
  obtain ⟨P,p,e⟩ := omega_product_equinumerous M
  obtain ⟨w,d,i⟩ := omegaReservoir p
  obtain ⟨g,m,j,_⟩ := (e.trans h.2).reads
  have a (x) (hx : M.mem x k.v) := (atG d (nat_sub_omega k x hx)).1
  obtain ⟨t,ht,_⟩ := assemble (n:=k) ((V.const g).rd ((V.const w).rd (V.root M)))
    (fun x hx => m _ (a x hx)) (fun x y hx hy l =>
      i _ _ (nat_sub_omega k x hx) (nat_sub_omega k y hy) (j _ _ (a x hx) (a y hy) l))
  exact ⟨_,ranSize ht⟩

/-- The fixed map to Q × C lets the chosen triple certify its priority by a
singleton real. Every other triple uses at most two of its three points. -/
theorem paddedU (ad : AD M) (k : N M) : Unordered (S (S (S k))) (quot M) := by
  obtain ⟨J,j,o⟩ := (fixedJ M ad).2
  apply makeU (leftV ((V.const J).rd (topTripleV M J))) (qPoint M)
  intro B h q hq
  obtain ⟨X,s⟩ := anchors k h
  obtain ⟨R,m,r,b,c⟩ := thinCap ad J X h
  have v : M.mem (M.pair m.v m.v) (cantor M) := by
    apply (M.power_spec _ _).mpr
    intro i hi
    rcases (M.pair_spec _ _ _).mp hi with rfl|rfl <;> exact m.ok
  obtain ⟨T,t,u⟩ := o _ r (M.ordered q (M.pair m.v m.v))
    ⟨q,_,hq,v,(op_iff _ _ _ _).mpr rfl⟩
  obtain ⟨U,d,e⟩ := extendTop (J:=J) s b t (by rw [scoreAt j u]; exact c)
  exact ⟨U,d,by rw [e,read_spec j u,leftE]⟩

theorem peel (hn : S k ≤ n) : ∃ l, n = S l ∧ k ≤ l := by
  rcases casesN n with rfl|⟨l,rfl⟩
  · exact (lt0 _ (Sle.mp hn)).elim
  · exact ⟨l,rfl,ltS.mp (Sle.mp hn)⟩

theorem omegaAll (ad : AD M) (hn : three M ≤ n) :
    (∃ W, Witness M n (ProdQ M M.omega) W) ∧
    (∃ f, Rule n M.omega (M.pair M.omega M.omega) f) ∧ Unordered n (ProdQ M M.omega) := by
  obtain ⟨P,p,t,o⟩ := omegaProductAllOrdered M ad
  have e := omegaEq p
  subst P
  have w := o n hn
  refine ⟨w,singleNec (ordinal (omegaLimit M).1) (fun _ a => a) w,?_⟩
  by_cases d : n = three M
  · subst n; exact ternaryU t
  obtain ⟨l,rfl,hl⟩ := peel hn
  obtain ⟨a,rfl,ha⟩ := peel hl
  obtain ⟨k,rfl,_⟩ := peel (k:=0) ha
  obtain ⟨T,r,q⟩ := omega_product_equinumerous M
  rw [omegaEq r] at q
  obtain ⟨z,hz⟩ := qPoint M
  exact carry q.symm ⟨_,(cart_spec (M:=M) _ _ _).mpr ⟨z,_,rfl,hz,M.infinity.1.1⟩⟩ (paddedU ad k)

end IU631Arbitrary
