import ReverseModel224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {x y W r₀ : Real M} {o g h p q : Fn M} {j : M.obj} {m n w i : N M}

theorem uniform_program (ad : AD M) (z : ZeroOne M) (c : Common M b j x) :
    ∃ (W : Real M) (k e : N M), Large W k ∧
      ∀ r, ¬ OpenAt W 0 r → Evaluated (join (IU222FO.row M b j) r) x e := by
  let P := fun i t => ¬ Evaluated (X M b t j) x (asN M i)
  have dp : D (base M).up (fun t => P t.1 t.2) := by unfold P X IU222FO.row; cone224
  have cs := finite_countable (single_fin M j)
  apply byContradiction
  intro bad
  have a (i) (_ : M.mem i M.omega) : Typical M (single M j) (P i) := by
    let Q := fun r => Evaluated (join (IU222FO.row M b j) r) x (asN M i)
    have d : Region M Q := fun u => definable_evaluated ((RV.const _).join u)
      (RV.const _) (Num.const _)
    apply (singleTape ad j (P:=fun r => ¬Q r) (fun u => (d u).neg)).mpr
    apply ofThin
    have v : Vanishes Q := by
      apply byContradiction
      intro nv
      obtain ⟨W,k,l,t⟩ := inner ad d nv
      exact bad ⟨W,k,asN M i,l,t⟩
    exact fun k => (v k).sub fun _ => not_not.mp
  obtain ⟨t,_,u,h⟩ := IU222FO.realize (fair ad z) cs
    (typical_pair (simultaneous_of_ad ad cs (countable_omega M) P dp a) c)
  obtain ⟨e,p⟩ := (indexed_iff _ _).mpr h
  exact u e.v e.ok (by rwa [asN_v])

end Joined224
