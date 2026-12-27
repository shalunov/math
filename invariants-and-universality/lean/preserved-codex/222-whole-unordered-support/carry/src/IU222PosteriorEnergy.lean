import IU222SimultaneousEnergy
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z : Real M → Real M} {T : N M → Real M → Prop}

theorem uniformInfiniteD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) :
    ChoiceDef M (fun z => InfiniteVariation P X Y T (lo z) (lo (hi z)) (hi (hi z))) := by
  intro Γ A z r h v
  let k := (Num.norm (V.last A)).up.up.up
  let n := (Num.norm (V.last A.up)).up.up
  let m := (Num.norm (V.last A.up.up)).up
  let b := Num.norm (V.last A.up.up.up)
  let q := h.up.up.up.up
  exact D.allN (D.exN (D.exN ((p v.up.up.up).and (D.allN ((m.le b).imp
    ((weightedD (weightedD b (weightedD b b)) k).le
      (uniformVarD p x y t q.lo q.hi.lo q.hi.hi b n v.up.up.up.up)))))))

theorem simultaneous_variation (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (t : ChoiceDef M T) :
    AE M (fun r => ∀ i o d, FiniteVariation P X Y T i o d r) := by
  let F := fun z => InfiniteVariation P X Y T (lo z) (lo (hi z)) (hi (hi z))
  have f : ChoiceDef M F := uniformInfiniteD p x y t
  have g : Region M (fun r => ∀ z, ¬F z r) := by
    intro Γ A r v
    exact D.allN (f (Num.norm (V.last _)) v.up).neg
  have q : AE M (fun r => ∀ z, ¬F z r) := by
    apply (raw_law ad g).mpr
    intro k
    apply (thin_sum ad f (k:=k) (fun _ => variation_null ad p x y t _ _ _ _)).sub
    intro r h
    obtain ⟨z,e⟩ := not_forall.mp h
    exact ⟨z,not_not.mp e⟩
  apply q.imp
  intro r u i o d v
  have h := u (cp i (cp o d))
  simp only [F,lo_cp,hi_cp] at h
  obtain ⟨k,e⟩ := not_forall.mp h
  refine ⟨k,fun n m => ?_⟩
  obtain ⟨b,g⟩ := not_forall.mp (fun l => e ⟨n,m,v,l⟩)
  have l : m ≤ b := byContradiction fun t => g fun a => (t a).elim
  exact ⟨b,l,(split_lt _ _).resolve_right fun a => g (fun _ => a)⟩

def PosteriorEnergy (P : Real M → Prop) (X Y Z : Real M → Real M) (r : Real M) :=
  PairedLaw P X Y Z r ∧
  (∀ i o d, FiniteVariation P X Y (Indexed Y Z) i o d r) ∧
  (∀ i o d, FiniteVariation P X Z (Indexed Z Y) i o d r)

theorem posterior_energy (ad : AD M) (h : ChangeData P X Y Z) :
    AE M (PosteriorEnergy P X Y Z) :=
  (paired_law ad h).both ((simultaneous_variation ad h.domain h.input h.left
    (indexTests h)).both (simultaneous_variation ad h.domain h.input h.right
      (indexTests h.swap)))

end IU222FO.Decode
