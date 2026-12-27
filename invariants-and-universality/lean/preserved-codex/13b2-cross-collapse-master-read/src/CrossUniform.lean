import CrossAgreement
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {S : IU11121.Forcing.Order M.toSets} (B : Presentation S) {τ Y : M.obj}

theorem digit_family (I : M.obj) (m : M.Map τ M.omegaTwo Y) :
    ∃ N E, M.Map N M.omegaTwo E ∧
      ∀ x, M.mem x M.omegaTwo → DigitTable B I (M.app τ x) (M.app N x) := by
  obtain ⟨X,c⟩ := M.cartesian I B.carrier
  obtain ⟨r,h⟩ := M.relate M.omegaTwo (M.power X)
    (push τ (push I (push B.carrier (M.env B.edges))))
    (fun s => ∃ t, M.atPair (s 2) (s 0) t ∧
      ∀ i p, M.mem i (s 3) → M.mem p (s 4) → (M.atPair (s 1) i p ↔
        ∃ v, Checked M (s 4) i v ∧ Belongs M (s 5) p v t))
    (by repeat first | apply dChecked | apply dBelongs | apply D.atPair | apply D.atom |
        apply D.both | apply D.iff | apply D.every | apply D.some | apply D.imp)
  change M.Rel M.omegaTwo (M.power X) r (fun x f => ∃ t, M.atPair τ x t ∧
      ∀ i p, M.mem i I → M.mem p B.carrier → (M.atPair f i p ↔
        ∃ v, Checked M B.carrier i v ∧ Belongs M B.edges p v t)) at h
  obtain ⟨N,l,u⟩ := select h (fun x hx => by
    obtain ⟨f,k⟩ := digits B I (M.app τ x)
    exact ⟨f,(M.laws.power_spec _ _).mpr (fun _ v => (c _).mpr (k.1 _ v)),_,
      (m.2 _ hx).2,k.2⟩)
  refine ⟨N,_,l,?_⟩
  intro x hx
  obtain ⟨t,ht,q⟩ := u x hx
  rw [map_at m ht]
  exact ⟨fun _ b => (c _).mp ((M.laws.power_spec _ _).mp (l.2 _ hx).1 _ b),q⟩

end IU13B2.Dyadic.Cross
