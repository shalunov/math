import IU222StableGrids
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


variable {T L : N M → Real M → N M} {f g : Fn M} {a z : N M} {W : Stream M}

def DiffuseComponent (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (L : N M → Real M → N M) (a : N M) :=
  ∀ W, StreamD M W → ¬Anchor k f G E n T b d L a W

def Escapes (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (L : N M → Real M → N M) (a : N M)
    (s : Real M) (j : N M) (w : Real M) (r : Real M) :=
  ∀ i, i < n → L i r = a → ∀ v, Nonzero d v →
    ¬Near k f G E n T b d r i v s j w

theorem escape_all (ad : AD M) (h : Chart k f) (t : Indices M T) (e : Indices M L)
    (c : DiffuseComponent k f G E n T b d L a) (s : Real M) :
    AE M (fun r => ∀ j w, Escapes k f G E n T b d L a s j w r) := by
  let Q := fun j => Escapes k f G E n T b d L a s (lo j) (unword (hi j))
  have q : ChoiceDef M Q := by
    intro Γ A j r y u
    let i := Num.norm (V.last A)
    let v := RV.view (V.last A.up)
    exact D.allN ((i.lt (Num.const _)).imp (((e i u.up).eq (Num.const _)).imp
      (allR ((directionD d v).imp (nearD h G E n t b d u.up.up i.up v (RV.const s)
        y.lo.up.up (unwordD y.hi.up.up)).neg))))
  have z (j) : AE M (Q j) := by
    have H := c _ (traceAtD h G E n t b d s (lo j) (unword (hi j)))
    unfold Anchor at H
    obtain ⟨R,p⟩ := not_forall.mp H
    obtain ⟨w,l⟩ := not_imp.mp p
    exact w.imp fun r g i u e v x y => l ⟨r,g,i,u,e,v,x,y⟩
  apply (codes_ae ad q z).imp
  intro r m j w i p u v l y
  have B := m (cp j (Cyl w d))
  simp only [Q,lo_cp,hi_cp] at B
  apply B _ p u _ l
  have z : Ball k f G E n T b d (traceAt k f G E n T b d r i v) s j (Cyl w d) :=
    (in_ball _ _ _ _ _ _ _ _ _ _ _ _).mpr (Close.swap y)
  exact Close.swap z

end Directions
end IU222FO.Decode
