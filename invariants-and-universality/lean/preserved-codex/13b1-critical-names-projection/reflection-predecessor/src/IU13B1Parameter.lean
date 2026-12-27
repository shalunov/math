import IU13B1Uniform
import IU13B1ColumnJoin

/-! A single internal listing of stage reals suffices. An early occurrence
is given by one row of that list. No small family of parameters or
regressive map needs to be supplied. -/
namespace IU13B1.Reflection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {a i x y b S f F : M.obj}
open IU16410.ZFCModel.Columns13B1

theorem fixed_real {B : M.obj} (s : Stationary M S)
    (z : output M M.omegaTwo M.omegaOne M.omega B)
    (m : M.Map f S (M.power M.omega))
    (early : ∀ a, M.mem a S → ∃ b i, M.mem b a ∧ M.mem i M.omegaOne ∧
      row M B b i = M.app f a) :
    ∃ b T v X, M.mem b M.omegaTwo ∧ Stationary M T ∧ M.sub T S ∧
      (∀ a, M.mem a T → M.mem b a ∧ ∃ i, M.mem i M.omegaOne ∧ row M B b i = M.app f a) ∧
      M.mem v (M.power M.omega) ∧ M.sub X T ∧ unbounded M X ∧
      ∀ a, M.mem a X → M.app f a = v := by
  obtain ⟨D,t⟩ := M.relate M.omegaTwo (M.power M.omega) (M.env B)
    (fun u => ∃ i, entry M (u 2) (u 0) i (u 1)) (by unfold entry; int16410)
  change M.Rel M.omegaTwo (M.power M.omega) D (fun b v => ∃ i, entry M B b i v) at t
  obtain ⟨F,h,r⟩ := M.sections M.omegaTwo (M.power M.omega) D
  have val (b) (hb : M.mem b M.omegaTwo) (v) :
      M.mem v (M.app F b) ↔ ∃ i, M.mem i M.omegaOne ∧ row M B b i = v := by
    constructor
    · intro hv
      have l := (M.laws.power_spec _ _).mp (h.2 _ hb).1 _ hv
      obtain ⟨i,k⟩ := (t.2 _ _ hb l).mp ((r _ hb _ l).mp hv)
      exact ⟨i,((entry_iff z).mp k).2⟩
    · rintro ⟨i,hi,rfl⟩
      have y := row_real z hb hi
      exact (r _ hb _ y).mpr ((t.2 _ _ hb y).mpr ⟨i,(entry_iff z).mpr ⟨hb,hi,rfl⟩⟩)
  have sm (b) (hb : M.mem b M.omegaTwo) : M.AtMost (M.app F b) M.omegaOne := by
    obtain ⟨R,q⟩ := M.relate (M.app F b) M.omegaOne (push B (M.env b))
      (fun u => entry M (u 2) (u 3) (u 1) (u 0)) (by unfold entry; int16410)
    change M.Rel _ _ R (fun v i => entry M B b i v) at q
    apply disjoint_codes q
    · intro v hv
      obtain ⟨i,hi,p⟩ := (val _ hb v).mp hv
      exact ⟨i,hi,(entry_iff z).mpr ⟨hb,hi,p⟩⟩
    · exact fun _ _ _ _ _ _ p q => ((entry_iff z).mp p).2.2.symm.trans
        ((entry_iff z).mp q).2.2
  obtain ⟨b,T,v,X,hb,l,u,w,x,sub,far,c⟩ := freeze s m h sm (fun a ha => by
    obtain ⟨b,i,p,q,d⟩ := early a ha
    exact ⟨b,p,(val b (M.laws.omegaTwo_spec.1.1.1 _ (s.1 _ ha) _ p) _).mpr ⟨i,q,d⟩⟩)
  exact ⟨b,T,v,X,hb,l,u,fun a ha => ⟨(w a ha).1,(val b hb _).mp (w a ha).2⟩,
    (M.laws.power_spec _ _).mp (h.2 _ hb).1 _ x,sub,far,c⟩

end IU13B1.Reflection
