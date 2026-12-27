import MaskProduct1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}
variable {v s l r u w A B C : M.obj}

def MaskCode (M : ZFCModel.{0}) (S f e O n v r D : M.obj) :=
  ∃ l, M.Map l n S ∧ RawWordValue M S f e O l n e ∧
    ∀ i j, M.mem i n → M.atPair v i j →
      (M.mem j D → ∀ b, M.atPair r i b → M.atPair l i b) ∧ (¬ M.mem j D → M.atPair l i e)

theorem mask_read (H : GroupCode M) (hn : M.mem n M.omega) (hv : M.Map v n M.omega)
    (hr : M.Map r n H.carrier) (D : M.obj) :
    MaskCode M H.carrier H.mul H.id M.empty n v r D ↔ Mask H n v r D := by
  constructor
  · rintro ⟨l,m,g,t⟩
    refine ⟨l,m,(raw_word_value H hn m).mp g,?_⟩
    intro i hi
    have z := t _ _ hi (hv.2 _ hi).2
    exact ⟨fun a => map_at m (z.1 a _ (hr.2 _ hi).2),fun a => map_at m (z.2 a)⟩
  rintro ⟨l,m,g,t⟩
  refine ⟨l,m,(raw_word_value H hn m).mpr g,?_⟩
  intro i j hi b
  obtain rfl := map_at hv b
  refine ⟨?_,fun no => (t i hi).2 no ▸ (m.2 _ hi).2⟩
  intro p b l'
  rw [← map_at hr l',← (t i hi).1 p]
  exact (m.2 _ hi).2

theorem masks (h : Abelian H) (hn : M.mem n M.omega) (hv : M.Map v n M.omega)
    (hr : M.Map r n H.carrier) (sing : ∀ i, M.mem i M.omega → Mask H n v r (M.singleton i)) :
    ∀ i, M.mem i M.omega → Mask H n v r i := by
  have base : Mask H n v r M.empty := by
    obtain ⟨l,m,f⟩ := constant_graph n H.unit_mem
    obtain ⟨w,g,b⟩ := constant_graph (M.succ n) H.unit_mem
    have j := (M.mem_succ n n).mpr (.inr rfl)
    refine ⟨l,m,⟨w,⟨g,b _ (nat_pos (M.laws.infinity.1.2 _ hn) (succ_ne _ _)),?_⟩,
      b n j ▸ (g.2 _ j).2⟩,fun i hi => ⟨fun y => (M.laws.empty_spec _ y).elim,fun _ => f i hi⟩⟩
    intro i hi
    rw [b _ ((M.mem_succ _ _).mpr (step_le (M.omega_ord.1 _ hn _ hi) hn hi)),
      b _ ((M.mem_succ _ _).mpr (.inl hi)),f i hi]
    exact (H.unit_law _ H.unit_mem).1.symm
  have read := mask_read H hn hv hr
  have all : ∀ i, M.mem i M.omega → MaskCode M H.carrier H.mul H.id M.empty n v r i := by
    refine M.induct (push H.carrier (push H.mul (push H.id (push M.empty (push n (push v (M.env r)))))))
      (fun t => MaskCode M (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 0))
      (by unfold MaskCode
          repeat first | apply dRawWordValue | apply ZFCModel.D.graph | apply ZFCModel.D.atPair |
            apply ZFCModel.D.atom | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.both |
            apply ZFCModel.D.every | apply ZFCModel.D.some)
      ((read _).mpr base) ?_
    intro i hi t
    exact (read (M.succ i)).mpr (mask_step h hn ((read i).mp t) (sing i hi))
  exact fun _ hi => (read _).mp (all _ hi)

theorem finite_variables (hn : M.mem n M.omega) (hv : M.Map v n M.omega) :
    ∃ i, M.mem i M.omega ∧ ∀ j, M.mem j n → M.mem (M.app v j) i := by
  have all : ∀ a, M.mem a M.omega → M.mem a (M.succ n) →
      ∃ i, M.mem i M.omega ∧ ∀ j y, M.mem j a → M.atPair v j y → M.mem y i := by
    refine M.induct (push (M.succ n) (push M.omega (M.env v)))
      (fun t => M.mem (t 0) (t 1) → ∃ i, M.mem i (t 2) ∧
        ∀ j y, M.mem j (t 0) → M.atPair (t 3) j y → M.mem y i)
      (by sets16410) (fun _ => ⟨_,M.laws.infinity.1.1,fun _ _ h => (M.laws.empty_spec _ h).elim⟩) ?_
    intro a _ ih b
    have i := pred_lt hn b
    obtain ⟨k,hk,d⟩ := ih ((M.mem_succ _ _).mpr (.inl i))
    obtain ⟨w,u,l,q⟩ := nat_upper hk (M.laws.infinity.1.2 _ (hv.2 _ i).1)
    refine ⟨w,u,?_⟩
    intro j y hj e
    rcases (M.mem_succ a _).mp hj with v'|rfl
    · exact l _ (d _ _ v' e)
    exact q _ ((M.mem_succ _ _).mpr (.inr (map_at hv e).symm))
  obtain ⟨i,hi,d⟩ := all n hn ((M.mem_succ _ _).mpr (.inr rfl))
  exact ⟨_,hi,fun _ hj => d _ _ hj (hv.2 _ hj).2⟩

end IU1796.Lower
