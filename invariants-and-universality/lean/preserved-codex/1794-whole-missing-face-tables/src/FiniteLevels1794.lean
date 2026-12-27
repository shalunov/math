import FiniteConflicts1794

/-! Use the actual finite ordinals of omega, with internally coded finite graphs. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {A : Type (u+1)}

def omegaCode : Obj.{u} := ordPreset (ℵ₀ : Cardinal.{u+1}).ord

theorem finite_level (hi : i ∈ omegaCode) :
    ∃ (A : Type (u+1)) (_ : Fintype A) (v : A → Obj.{u}), Enumeration i v := by
  obtain ⟨α,hα,e⟩ := (ordinal_member _ _).mp hi
  rw [ord_aleph0] at hα
  have fin : Finite α.ToType := lt_aleph0_iff_finite.mp
    ((mk_toType α).trans_lt (Ordinal.card_lt_aleph0.mpr hα))
  exact ⟨_,Fintype.ofFinite α.ToType,ordLabel α,
    fun _ => (PSet.Mem.congr_right e).trans ((ordinal_enum α).all _),(ordinal_enum α).inj⟩

theorem level_of_finite (A : Type (u+1)) [Finite A] :
    ∃ i ∈ omegaCode, ∃ v : A → Obj.{u}, Enumeration i v := by
  obtain ⟨f⟩ := Cardinal.eq.mp (mk_ord_toType #A).symm
  have t := ordinal_enum (#A).ord
  refine ⟨_,(ordinal_member _ _).mpr ⟨_,ord_lt_ord.mpr (mk_lt_aleph0 (α := A)),.refl _⟩,
    fun a => ordLabel (#A).ord (f a),fun x => ?_,fun _ _ e => f.injective (t.inj _ _ e)⟩
  rw [t.all]
  exact ⟨fun ⟨i,h⟩ => ⟨f.symm i,by rw [f.apply_symm_apply];exact h⟩,fun ⟨_,h⟩ => ⟨_,h⟩⟩

theorem Ground.finite_graph (d : Ground V) (hk : K ∈ V) (A : Type (u+1))
    [Finite A] (f : A → Obj.{u}) (h : ∀ a, f a ∈ V) :
    ∃ s ∈ V, ∀ z, z ∈ s ↔ ∃ a, z.Equiv (f a) := by
  classical
  let := Fintype.ofFinite A
  suffices ∀ t : Finset A, ∃ s ∈ V, ∀ z, z ∈ s ↔ ∃ a ∈ t, z.Equiv (f a) by
    simpa only [Finset.mem_univ,true_and] using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨_,hs,r⟩ := d.sep hk (fun x => ¬x.Equiv x) (.neg (.eq .root .root))
    exact ⟨_,hs,fun z => (r _).trans ⟨fun h => (h.2 (.refl _)).elim,
      fun ⟨_,he,_⟩ => (Finset.notMem_empty _ he).elim⟩⟩
  | @insert a t _ ih =>
    obtain ⟨_,hs,r⟩ := ih
    obtain ⟨_,hu,m⟩ := d.adjoin hs (h a)
    refine ⟨_,hu,fun z => ?_⟩
    rw [m,r]
    constructor
    · rintro (⟨_,ht,e⟩|e)
      · exact ⟨_,Finset.mem_insert_of_mem ht,e⟩
      · exact ⟨_,Finset.mem_insert_self _ _,e⟩
    · rintro ⟨b,hb,e⟩
      rcases Finset.mem_insert.mp hb with rfl|u
      · exact .inr e
      · exact .inl ⟨_,u,e⟩

theorem SingularData.up (s : SingularData V K M) (hi : i ∈ K) : ∃ j ∈ K, i ∈ j := by
  obtain ⟨_,_,_,r⟩ := s.sequence
  obtain ⟨_,_,_,hj,_,t⟩ := r _ hi
  exact ⟨_,hj,t⟩

theorem SingularData.finite_bound (s : SingularData V K M) (t : Finset A)
    (f : A → Obj.{u}) (h : ∀ a, f a ∈ K) :
    ∃ i ∈ K, ∀ a ∈ t, f a ∈ i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨_,s.short,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a t _ ih =>
    obtain ⟨_,hi,v⟩ := ih
    obtain ⟨_,hj,m⟩ := s.up (h a)
    obtain ⟨_,hn,h₁,h₂⟩ := s.ordinal.max hi hj
    refine ⟨_,hn,fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl|u
    · exact PSet.subset_iff.mp h₂ m
    · exact PSet.subset_iff.mp h₁ (v _ u)

end IU1794.Extension.Internal.Ordinary.Total
end
