import IU1772PrefixRead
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

theorem promote {im : i ∈ M} {jm : j ∈ M} (s : i ⊆ e) (sub : j ⊆ i)
    (h : pair a f ∈ (stage d₁ jm).carrier) : pair a f ∈ (stage d₁ im).carrier := by
  obtain ⟨ha,hf,m,g⟩ := (stage_iff d₁ jm (fun _ k => s (sub k))).mp h
  refine (stage_iff d₁ im s).mpr ⟨ha,hf,?_,?_⟩
  · intro x p
    obtain ⟨k,y,u,z,rfl⟩ := mem_prod.mp (m p)
    exact pair_mem_prod.mpr ⟨sub y,z⟩
  intro k y K q
  by_cases l : k ∈ j
  · exact g k l K q
  exact fun _ _ p => (l (pair_mem_prod.mp (m p)).1).elim

def Backed (im : i ∈ M) (b u : ZFSet.{u}) :=
  ∀ j ∈ i, ∀ x ∈ letters t, pair j x ∈ u → ∀ y ∈ letters t, pair j y ∈ u →
    ∃ a f, pair a f ∈ (stage d₁ im).carrier ∧ pair b a ∈ P.orderCode ∧
      f ⊆ u ∧ pair j x ∈ f ∧ pair j y ∈ f

theorem assemble {im : i ∈ M} (s : i ⊆ e) (oi : OrdinalSet i)
    (hb : b ∈ P.carrier) (hu : u ∈ Short M n (entries e t))
    (m : u ⊆ entries i t) (w : Backed d₁ im b u) :
    pair b u ∈ (stage d₁ im).carrier := by
  refine (stage_iff d₁ im s).mpr ⟨hb,hu,m,?_⟩
  intro j
  induction j using ZFSet.inductionOn with
  | _ j ih =>
    intro ji K ik
    have je := s ji
    have jm := d₁.space.down d₁.em je
    have o := d₁.ord.sub je
    have ji' : j ⊆ i := fun _ => oi.1 _ ji _
    have sub : j ⊆ e := fun _ k => s (ji' k)
    let Q := stage d₁ jm
    have r : pair b (trim j t u) ∈ Q.carrier := by
      obtain ⟨p,x,y⟩ := short_iff.mp (trim_small d₁.space d₁.nm jm d₁.tm hu)
      refine (stage_iff d₁ jm sub).mpr ⟨hb,short_iff.mpr ⟨?_,x,y⟩,p,?_⟩
      · exact fun _ k => (short_iff.mp hu).1 (mem_inter.mp k).1
      intro k l L a
      unfold Admitted
      rw [trim_twice (t := t) (f := u) (show k ⊆ j from fun _ => o.1 _ l _)]
      exact Legal.cut (ih k l (ji' l) L a)
    have both (x) (hx : x ∈ letters t) (k : pair j x ∈ u)
        (y) (hy : y ∈ letters t) (l : pair j y ∈ u) :
        One M Q.carrier Q.orderCode (wire M (prod t t) Q.carrier R j) t (pair b (trim j t u)) x ∧
        Two M Q.carrier Q.orderCode (guest M t Q.carrier K)
          (pull M (prod t t) Q.carrier (host M t P.carrier)) t (pair b (trim j t u)) x y := by
      obtain ⟨a,f,h,le,sub,k',l'⟩ := w j ji x hx k y hy l
      have p := restrict_stage d₁ s jm o ji' h
      have q := (stage_order d₁ r p).mpr ⟨le,trim_mono sub⟩
      have g := ((stage_iff d₁ im s).mp h).2.2.2 j ji K ik
      have z := Legal.lower (P := Q) (p := ⟨_,p⟩) (q := ⟨_,r⟩) q g
      exact ⟨(z x hx k').1,(z x hx k').2 y hy l'⟩
    exact fun x hx k => ⟨(both x hx k x hx k).1,fun y hy l => (both x hx k y hy l).2⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end
