import Matching224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits)

theorem positive_cone (ad : AD M) (x y : Real M) :
    (¬ IU863.AE (fun r => ¬ TLe x (join y r))) ↔ TLe x y := by
  let j := M.empty
  let b := rowsOf M (single M j) (fun _ => y)
  have eq : IU222FO.row M b j = y := row_rowsOf (RV.const _) (single_mem.mpr rfl)
  have d : Region M (fun r => ¬ TLe x (join y r)) :=
    fun u => (D.TLe (RV.const _) ((RV.const _).join u)).neg
  rw [← singleTape ad j d]
  constructor
  · intro h
    have z : ZeroOne M := zero_one_of_ad M ad
    have c : Common M b j x := by
      apply byContradiction
      intro e
      apply h
      apply (forces z b j x).imp
      intro r _ g t
      apply e
      apply g
      rwa [X,eq]
    exact eq ▸ (show TLe x (IU222FO.row M b j) from legal_of_common ad z c)
  intro a h
  obtain ⟨r,_,t⟩ := IU222FO.realize (fair_facts_of_ad M ad)
    (finite_countable (single_fin M j)) h
  exact t (a.trans (join_l _ _))

theorem independent_lowers (ad : AD M) (cj : CountableIn M J) (b : M.obj)
    {j k : M.obj} (hj : M.mem j J) (hk : M.mem k J) (ne : j ≠ k) :
    Typical M J (fun r => degree (X M b r j) ≠ degree (X M b r k) ∧
      ∀ x : Real M, TLe x (X M b r j) → TLe x (X M b r k) →
        TLe x (IU222FO.row M b j) ∧ TLe x (IU222FO.row M b k)) := by
  have m := fair_facts_of_ad M ad
  exact (typical_pair (pair_law m cj b hj hk ne)
    (pair_law m cj b hk hj (Ne.symm ne))).imp fun _ _ p =>
      ⟨p.1.1,fun x a d => ⟨legal_of_common ad m.zero_one (p.1.2 x d a),
        legal_of_common ad m.zero_one (p.2.2 x a d)⟩⟩

theorem full_restriction (ad : AD M) (cj : CountableIn M J)
    (act : Action M J H) (hb : IU222FO.Rows M J b) (p : Preserves M J H b)
    {E : M.obj} (sub : M.sub L J) (h : Typical M L (fun r => M.mem (draw M L b r) E)) :
    Typical M J (fun r => ∀ y, M.mem y (IU224.sample M J H b r) →
      M.mem (IU224.restrict M L y) E) :=
  all_representatives ad (zero_one_of_ad M ad) cj act hb p sub h

theorem orbit_family_iff (ad : AD M)
    (ci : CountableIn M I) (cj : CountableIn M J)
    (li : Layout M I e) (lj : Layout M J d) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (act : Action M J H) (p : Preserves M J H b) :
    OrbitRK M I G a J H b T U ↔
      ∃ f, M.mem f (Witness M I G J H T) ∧ IU224.Family M I G a e J H b d T U f :=
  (orbit_iff ad ci cj li lj).trans
    (countable_RK ad (zero_one_of_ad M ad) ci cj li lj u ha hb act p)

end Joined224
