import IU1772SpineName
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
open IUActualGroundForcing ZFSet Thin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


theorem tail_club (W : Space N) (tm : t ∈ N) (ot : OrdinalSet t) (ht : High t t) (xt : x ∈ t) :
    ∃ C ∈ N, Club t C ∧ ∀ z ∈ C, x ∈ z := by
  have v := two tm (W.down tm xt)
  have cm : ZFSet.sep (fun y => x ∈ y) t ∈ N := sep_mem W tm v _
    (Test.mem (parameter v 1) input)
  refine ⟨_,cm,⟨fun _ k => (mem_sep.mp k).1,?_,?_⟩,fun _ k => (mem_sep.mp k).2⟩
  · intro y yt
    obtain ⟨z,zt,xz,yz⟩ := join_cut ot ht xt yt
    exact ⟨_,mem_sep.mpr ⟨zt,xz⟩,yz⟩
  intro z zt ne p
  obtain ⟨i,iz⟩ := ne
  obtain ⟨w,wz,wc,_⟩ := p i iz
  exact mem_sep.mpr ⟨zt,ot.2.1 _ zt _ wz _ (mem_sep.mp wc).2⟩

def TraceRow (M N n t A F : ZFSet.{u}) :=
  Regular N t ∧ A ⊆ t ∧ (∀ C ∈ N, Club t C → ∃ z ∈ C, z ∈ A) ∧
  SequenceOn t A F ∧ Successors N t F ∧
  (∀ i ∈ t, ∀ z ∈ t, TraceAt N t F i z ↔ pair i z ∈ F) ∧
  (∀ i ∈ t, ∀ z, pair i z ∈ F →
    (LimitIndex i → ∀ x, x ∈ z ↔ ∃ j ∈ i, ∃ w, pair j w ∈ F ∧ x ∈ w) ∧
    (¬LimitIndex i → z ∈ A ∧ Cof M z n ∧ Cof N z n))

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)

include lbl in
theorem named_traces (h : Hyp M D L) (ht : t ∈ M) (hj : j ∈ e) :
    ∃ Z Y : Code P₀,
      ReadsTable P₀ (trimmed M (P₀).carrier n t j) Z ∧
      ReadsTable P₀ (traceEvents P₀ B ht Z) Y ∧
      ∀ G : Set (P₀).Conditions, Generic P₀ G →
        let Np := extension P₀ G
        TraceRow M Np n t (Z.get G) (Y.get G) ∧
        (∀ z ∈ t, z ∈ Z.get G ↔ Cof M z n ∧ ∃ p ∈ G, LowerPoint M j z p.val) := by
  have W := d₀.space
  have hn := W.down d₀.bound lbl.1
  have he := W.down d₀.bound lbl.2.2.1
  obtain ⟨dn,_,nt,_⟩ := d₀.true_labels hi lbl
  obtain ⟨Z,r,read⟩ := trimmed_name B P₀ hn ht (W.down he hj)
  obtain ⟨Y,q,s⟩ := sequence_name P₀ B ht Z
  obtain ⟨R,_,k⟩ := prepared_rows d₀ hi lbl B h
  refine ⟨Z,Y,r,q,?_⟩
  intro G gen Np
  have W' := generic_space B gen
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) gen
  obtain ⟨_,_,rt,_,tr,_,co,hit⟩ := k _ gen
  have a : Z.get G ⊆ t := by
    intro z l
    obtain ⟨_,_,f⟩ := (r gen _).mp l
    exact (rel_pair.mp f).1
  have meets (C) (cm : C ∈ Np) (cl : Club t C) : ∃ z ∈ C, z ∈ Z.get G := by
    obtain ⟨z,l,_,_,m⟩ := hit _ hj _ cm cl
    exact ⟨z,l,(read gen _ (cl.1 l)).mpr ((tr.2 _ hj _ (cl.1 l)).mp m)⟩
  have high : High t (Z.get G) := by
    intro x xt
    obtain ⟨C,m,c,u⟩ := tail_club W' (sub ht) rt.1.1
      (fun _ l => larger W' (sub hn) nt.1 dn (sub ht) rt l) xt
    obtain ⟨z,k,l⟩ := meets C m c
    exact ⟨z,l,u _ k⟩
  have f := s G gen rt (high_index W' (sub ht) rt nt.1 dn) a high
  refine ⟨⟨rt,a,meets,f,successor_traces W' (sub ht) rt.1.1 f,
    fun _ _ _ l => trace_iff W' (sub ht) rt.1.1 f l,?_⟩,read gen⟩
  intro i it z p
  have zt := (pair_mem_prod.mp (f.1.1 p)).2
  refine ⟨fun l => continuous rt.1.1 f l p,?_⟩
  intro ne
  have u := (f.2 _ it _ zt p).1.2.resolve_left ne
  have v := (read gen _ zt).mp u
  exact ⟨u,v.1,co _ hj _ zt ((tr.2 _ hj _ zt).mpr v)⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
end
