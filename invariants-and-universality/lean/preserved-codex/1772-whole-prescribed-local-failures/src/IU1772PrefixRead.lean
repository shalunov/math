import IU1772PrefixOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (d₁ : Iteration P n t e R B₀ V Γ)
include d₁

def Admitted (jmem : j ∈ e) (K a f : ZFSet.{u}) :=
  let C := stage d₁ (d₁.space.down d₁.em jmem)
  Legal C.carrier C.orderCode M (wire M (prod t t) C.carrier R j) (guest M t C.carrier K)
    (pull M (prod t t) C.carrier (host M t P.carrier)) t j (pair a (trim j t f)) f

theorem stage_iff (im : i ∈ M) (s : i ⊆ e) :
    pair a f ∈ (stage d₁ im).carrier ↔ a ∈ P.carrier ∧ f ∈ Short M n (entries e t) ∧
      f ⊆ entries i t ∧ ∀ j (m : j ∈ i), ∀ K, pair j K ∈ B₀ → Admitted d₁ (s m) K a f := by
  have W := d₁.space
  have hm := host_mem W d₁.tm P.carrier_mem
  constructor
  · intro h
    have l := bounded d₁ h
    obtain ⟨ha,hf⟩ := pair_mem_prod.mp l
    have am := P.down P.carrier_mem ha
    have fm := W.down (short_ground d₁) hf
    obtain ⟨_,u,v⟩ := (current_iff (D := raw M P.carrier n t e) (V := V)
      (l := letters t) (i := i) (r := Γ) am fm).mp h
    refine ⟨ha,hf,u,?_⟩
    intro j m K k
    obtain ⟨Y,y,_⟩ := d₁.steps.1.2 j (s m)
    have z := v j m Y (pair_mem_prod.mp (d₁.steps.1.1 y)).2 y
    rw [read_step W d₁.em d₁.tm d₁.rm d₁.schedule.1 hm d₁.steps (s m) k y] at z
    exact ((gate_iff am fm).mp z).2
  · rintro ⟨ha,hf,sub,g⟩
    have am := P.down P.carrier_mem ha
    have fm := W.down (short_ground d₁) hf
    have l : pair a f ∈ raw M P.carrier n t e := pair_mem_prod.mpr ⟨ha,hf⟩
    refine (current_iff (V := V) (l := letters t) (i := i) (r := Γ) am fm).mpr ⟨l,sub,?_⟩
    intro j m Y _ y
    obtain ⟨K,k,_⟩ := d₁.schedule.1.2 j (s m)
    rw [read_step W d₁.em d₁.tm d₁.rm d₁.schedule.1 hm d₁.steps (s m) k y]
    exact (gate_iff am fm).mpr ⟨l,g j m K k⟩

theorem restrict_stage {im : i ∈ M} (s : i ⊆ e) (jm : j ∈ M)
    (o : OrdinalSet j) (sub : j ⊆ i) (h : pair a f ∈ (stage d₁ im).carrier) :
    pair a (trim j t f) ∈ (stage d₁ jm).carrier := by
  obtain ⟨ha,hf,_,g⟩ := (stage_iff d₁ im s).mp h
  have W := d₁.space
  have m := short_iff.mp hf
  have tm := inter_mem W m.2.1 (W.prod jm (letters_mem W d₁.tm))
  have r : trim j t f ⊆ f := fun _ q => (mem_inter.mp q).1
  refine (stage_iff d₁ jm (fun _ k => s (sub k))).mpr
    ⟨ha,short_iff.mpr ⟨fun _ q => m.1 (r q),tm,small_sub W d₁.nm m.2.2 tm r⟩,
      fun _ q => (mem_inter.mp q).2,?_⟩
  intro k p K l
  unfold Admitted
  rw [trim_twice (t := t) (f := f) (show k ⊆ j from fun _ => o.1 _ p _)]
  exact Legal.cut (g k (sub p) K l)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end
