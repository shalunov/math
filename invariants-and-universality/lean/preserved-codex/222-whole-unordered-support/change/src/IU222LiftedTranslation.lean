import IU222GeneratedEdits
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


def CarriesFlag (x E : Real M) (G : M.obj) (n d : N M) (F : Real M → N M → N M → Prop)
    (r s : Real M) : Prop :=
  (Safe E r ↔ Safe E s) ∧
  (Safe E r → Edge x E r s ∧ ∀ i, i < n → ∀ v, Nonzero d v →
    (F r i (Cyl v d) ↔ F s (mate G n r s i) (Cyl v d)))

theorem flagD (x E : Real M) (G : M.obj) (n d : N M) (f : Flags M F) :
    BinaryD M (CarriesFlag x E G n d F) := by
  intro Γ A r s u v
  let i := Num.norm (V.last A)
  let w := RV.view (V.last A.up)
  let j := Num.norm (V.last A.up.up)
  have z : D A.up.up (fun a => Nonzero d (view M a.2)) :=
    D.exN ((j.lt (Num.const _)).and ((bitD w.up j).eq (Num.const _)))
  let a := clearD acts E u
  let t := cylD w (Num.const d)
  exact (a.iff (clearD acts E v)).and (a.imp ((edgeD x E u v).and (D.allN
    ((i.lt (Num.const _)).imp (D.allR (z.imp ((f u.up.up i.up t).iff
      (f v.up.up (mateD G n u.up v.up i).up t))))))))

theorem flag_swap (o : Obstruction x n G C E) (g : CarriesFlag x E G n d F r s) :
    CarriesFlag x E G n d F s r := by
  refine ⟨g.1.symm,fun u => ?_⟩
  obtain ⟨a,w⟩ := g.2 (g.1.mpr u)
  refine ⟨a.rev,fun i l v z => ?_⟩
  have t := (w _ (matching o a.rev l).1 v z).symm
  rwa [inverse_match o a.rev l] at t

theorem flag_chain (o : Obstruction x n G C E) (g : CarriesFlag x E G n d F r s)
    (h : CarriesFlag x E G n d F s t) : CarriesFlag x E G n d F r t := by
  refine ⟨g.1.trans h.1,fun u => ?_⟩
  obtain ⟨a,w⟩ := g.2 u
  obtain ⟨y,z⟩ := h.2 (g.1.mp u)
  refine ⟨a.comp y,fun i l v e => ?_⟩
  have k := (w i l v e).trans (z _ (matching o a l).1 v e)
  rwa [compose_match o a y l] at k

structure FiniteSystem (G : M.obj) (E : Real M) (n b d : N M)
    (F : Real M → N M → N M → Prop) : Prop where
  coded : Flags M F
  first : ∀ r i, Safe E r → i < n → ∀ w, Level b w → ∀ s, Nonzero d s →
    (F r i (Cyl s d) ↔ F (change b w r) (mate G n r (change b w r) i) (Cyl s d))
  translate : ∀ r i, Safe E r → i < n → ∀ p, p < d → ∀ s, Nonzero d s →
    let t := shear b d p p 0 r
    F r i (Cyl s d) ↔ F t (mate G n r t i) (Cyl s d)
  skew : ∀ r i, Safe E r → i < n → ∀ p q, p < d → q < d → p ≠ q → ∀ s, Nonzero d s →
    let t := shear b d p q 0 r
    F r i (Cyl s d) ↔ F t (mate G n r t i) (Cyl (elementary p q s) d)

theorem finite_invariant (o : Obstruction x n G C E) (v : 0 < d)
    (f : FiniteSystem G E n b d F) : InvariantEvent G E n b d F := by
  have g : Generated b d (CarriesFlag x E G n d F) := by
    refine ⟨flagD _ _ _ _ _ f.coded,flag_swap o,flag_chain o,?_,?_⟩
    · intro r w l
      rw [← act_prefix]
      refine ⟨(safe_iff _ _ _).symm,fun u => ⟨(safe_edge x u _).1,?_⟩⟩
      rw [act_prefix]
      exact fun i z => f.first _ _ u z w l
    intro r p l
    rw [← act_shear l l]
    refine ⟨(safe_iff _ _ _).symm,fun u => ⟨(safe_edge x u _).1,?_⟩⟩
    rw [act_shear l l]
    exact fun i z => f.translate _ _ u z p l
  refine ⟨f.coded,?_,f.skew⟩
  intro r i u q m w
  have t : TailEq r (change m w r) := ⟨m,fun _ l =>
    (zero_bit (by rw [clip_bit,ite_eq_right (nlt l)])).symm⟩
  exact ((generate g v t).2 u).2 i q

end Directions
end IU222FO.Decode
