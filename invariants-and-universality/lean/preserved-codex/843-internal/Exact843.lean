import Sampler843
open IU842
noncomputable section
namespace IU843FO
universe u
variable {V : Type u} [S : L.Structure V] {z w X m ν i x a b s r : V}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable (Z : ZF z w)
include Z

omit Z in
theorem open_bor (op : opens w X a) : bor w X a :=
  ⟨op.1,fun _ hs => hs.2.1 a op⟩

theorem gate_exact (cantor : ∀ x, e x X ↔ sub x w) (pm : prob z w (allY X) X m)
    (fine : ∀ (i : NN Z) x a, e x X → cyl X i.val x a → mass Z m a ≤ i.fee)
    (t : Mass Z) (tu : t ≤ 1) :
    ∃ A, bor w X A ∧ mass Z m A = t ∧ ∀ r, e r A ↔ e r X ∧ Gate w X m r t.val := by
  obtain ⟨A,op,hA⟩ := gate_open Z pm.1 t
  exact ⟨A,open_bor op,gate_mass Z cantor pm fine t tu hA,hA⟩

theorem cylinder_exact (cantor : ∀ x, e x X ↔ sub x w) (pm : prob z w (allY X) X m)
    (fine : ∀ (i : NN Z) x a, e x X → cyl X i.val x a → mass Z m a ≤ i.fee)
    (pn : prob z w (allY X) X ν) (sample : Sampling z w X m ν s)
    (ni : N w i) (ca : cyl X i x a) (ab : inverseImage s a b) :
    bor w X b ∧ mass Z m b = mass Z ν a := by
  let F := Z.borelField X
  let L := mass Z ν (leftSet Z X i x)
  let U := mass Z ν (rightSet Z X i x)
  have wlt : L + mass Z ν a = U := interval_mass Z pn.1 ni ca
  have lu : L ≤ U := (le_add_of_nonneg_right (Mass.nn _)).trans wlt.le
  have u1 : U ≤ 1 := (Z.massMono pn.1 (rc Z _ _ _) (.refl _)).trans (Z.massOne pn).le
  obtain ⟨A,da,la,hA⟩ := gate_exact Z cantor pm fine L (lu.trans u1)
  obtain ⟨B,db,ub,hB⟩ := gate_exact Z cantor pm fine U u1
  obtain ⟨T,dt,ut,hT⟩ := gate_exact Z cantor pm fine 1 le_rfl
  have ax : sub A B := by
    intro y h
    obtain ⟨yc,g⟩ := (hA _).mp h
    obtain ⟨j,nj,lt⟩ := (gate_iff Z pm.1 y L).mp g
    exact (hB y).mpr ⟨yc,(gate_iff Z pm.1 y U).mpr ⟨j,nj,lt_of_lt_of_le lt lu⟩⟩
  obtain ⟨D,dd,hd⟩ := Z.fieldDiff F db da
  have md : mass Z m D = mass Z ν a := by
    have sum := Z.massSplit pm.1 da.1 dd.1 db.1
      (fun t at' td => ((hd _).mp td).2 at') (fun t => by have h := ax t; rw [hd]; tauto)
    rw [la,ub] at sum
    exact add_left_cancel (sum.trans wlt.symm)
  have fb (t : V) : e t b ↔ e t D ∨ (e t X ∧ ¬e t T ∧ agrees i x z) := by
    by_cases tc : e t X
    · obtain ⟨v,tv⟩ := sample.1.val tc
      have vc := (sample.1.typed tv).2
      have e : e t b ↔ agrees i x v := by
        refine (ab t).trans ⟨?_,fun g => ⟨v,tv,(ca v).mpr ⟨vc,g⟩⟩⟩
        rintro ⟨u,tu,ua⟩
        obtain rfl := sample.1.unique tu tv tc
        exact ((ca _).mp ua).2
      rw [e,draw_cylinder Z cantor pm.1 pn sample tv ni,hd,hA,hB,hT]
      change (¬Gate w X m t L.val ∧ Gate w X m t U.val ∨ _) ↔ _
      tauto
    · exact iff_of_false (fun h => tc (ZF.invSub sample.1 ab _ h))
        (fun h => h.elim (fun d => tc (dd.1 _ d)) (fun u => tc u.1))
  by_cases eq : agrees i x z
  · obtain ⟨E,de,he⟩ := F.compl T dt
    have me := Z.massComplement pm.1 dt.1
    rw [ut,Z.massOne pm,Z.remEq (show difference X T E from he)] at me
    have ez : mass Z m E = 0 := add_left_cancel (me.trans (add_zero _).symm)
    obtain ⟨V',dv,hv⟩ := Z.fieldUnion F dd de
    have un (t) : e t b ↔ e t D ∨ e t E := by
      rw [fb,he,and_iff_left eq]
    have be : b = V' := Z.ext (fun t => (un t).trans (hv t).symm)
    obtain ⟨u,vu,hu⟩ := Z.nullAdjoin (Z.fullField X) pm.1 (Z.atMass pm.1 dd.1)
      (show G m E z by have h := Z.atMass pm.1 de.1; rw [ez] at h; exact h)
    have bv : b = u := Z.ext (fun t => (un t).trans (hu t).symm)
    refine ⟨be.symm ▸ dv,?_⟩
    rw [bv,← md]
    exact Mass.ext (Z.valMass pm.1 vu)
  · have e : b = D := Z.ext (fun t => by rw [fb]; simp only [eq,and_false,or_false])
    rw [e]
    exact ⟨dd,md⟩
end IU843FO
