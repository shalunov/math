import IU4101InternalBankCollapse
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU823FO IU4101RawPayload IU4101ChartLift
open IU4102 IU4103
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem

noncomputable def bankIndex (e : M.obj) (x : M.obj) : N M :=
  asN M (read M e x)

noncomputable def bankSlots (e x : M.obj) : M.obj :=
  graphSet M.omega (fun n => (cp (bankIndex e x) (asN M n)).v)

theorem bankSlots_code (e : M.obj) : V (base M) (bankSlots e) := by
  apply graphSet_code (V.const M.omega)
  exact ((Num.norm (V.rd (V.const e) ((V.root M).up))).cp
    (Num.norm (V.last (base M)))).v

theorem bankSlots_exact (e x : M.obj) :
    maps (bankSlots e x) M.omega M.omega ∧ ∀ n k : M.obj,
      val (bankSlots e x) n k ↔ M.mem n M.omega ∧ k = (cp (bankIndex e x) (asN M n)).v := by
  apply built_graph M.omega
  · exact ((Num.const (bankIndex e x)).cp (Num.norm (V.root M))).v
  · intro n _
    exact (cp (bankIndex e x) (asN M n)).ok

theorem bank_slot_schedule {I e : M.obj}  :
    ∃ H : M.obj, graph H (el I) (fun h => maps h M.omega M.omega) ∧
      (∀ x h : M.obj, val H x h ↔ M.mem x I ∧ h = bankSlots e x) ∧
      (∀ x h k : M.obj, val H x h → M.mem k M.omega →
        ∃ n t : M.obj, M.mem n M.omega ∧ val h n t ∧ IU4102.le k t) := by
  obtain ⟨H,g,read⟩ := graph_exact (P := fun h => maps h M.omega M.omega) I (bankSlots_code e)
    (fun x _ => (bankSlots_exact e x).1)
  refine ⟨H,g,read,fun x h k hval kw => ?_⟩
  have e' := ((read x h).mp hval).2
  subst h
  let b : N M := ⟨k,kw⟩
  have normK : asN M k = b := asN_v b
  refine ⟨k,(cp (bankIndex e x) b).v,kw,?_,?_⟩
  · exact ((bankSlots_exact e x).2 k _).mpr ⟨kw,by rw [normK]⟩
  · rcases cpR (bankIndex e x) b with eq|lt
    · exact .inr (congrArg N.v eq)
    · exact .inl lt


theorem bank_slots_disjoint {I e x x' n n' k : M.obj}
    (g : IU4102.graph e (el I) (el M.omega))
    (inj : ∀ i j t : M.obj, val e i t → val e j t → i = j)
    (xx : M.mem x I) (xx' : M.mem x' I)
    (h : val (bankSlots e x) n k) (h' : val (bankSlots e x') n' k) :
    x = x' ∧ n = n' := by
  obtain ⟨nw,eq⟩ := (bankSlots_exact e x).2 n k |>.mp h
  obtain ⟨nw',eq'⟩ := (bankSlots_exact e x').2 n' k |>.mp h'
  have out : cp (bankIndex e x) (asN M n) = cp (bankIndex e x') (asN M n') :=
    N.ext (eq.symm.trans eq')
  obtain ⟨a,b⟩ := cp_inj out
  have vn := asN_v (⟨n,nw⟩ : N M)
  have vn' := asN_v (⟨n',nw'⟩ : N M)
  have e₁ := legal_read_old g xx
  have e₂ := legal_read_old g xx'
  have r₁ := asN_v (⟨read M e x,(typed g e₁).2⟩ : N M)
  have r₂ := asN_v (⟨read M e x',(typed g e₂).2⟩ : N M)
  unfold bankIndex at a
  rw [r₁,r₂] at a
  have eR : read M e x' = read M e x := (congrArg N.v a).symm
  exact ⟨inj x x' _ e₁ (eR ▸ e₂),
    congrArg N.v (vn.symm.trans (b.trans vn'))⟩

theorem actual_rank_slots (I : M.obj) (count : emb (el I) (el M.omega)) :
    ∃ e H : M.obj, graph H (el I) (fun h => maps h M.omega M.omega) ∧
      (∀ x h : M.obj, val H x h ↔ M.mem x I ∧ h = bankSlots e x) ∧
      (∀ x h k : M.obj, val H x h → M.mem k M.omega →
        ∃ n t : M.obj, M.mem n M.omega ∧ val h n t ∧ IU4102.le k t) ∧
      ∀ x x' h h' n n' k : M.obj, val H x h → val H x' h' →
        val h n k → val h' n' k → x = x' ∧ n = n' := by
  obtain ⟨e,eg,inj⟩ := count
  obtain ⟨H,hg,read,limit⟩ := bank_slot_schedule (I := I) (e := e)
  refine ⟨e,H,hg,read,limit,?_⟩
  intro x y h k n m t hv kv nt mt
  obtain ⟨xi,rfl⟩ := (read x h).mp hv
  obtain ⟨yi,rfl⟩ := (read y k).mp kv
  exact bank_slots_disjoint eg inj xi yi nt mt

end IU4101InternalCollapse
