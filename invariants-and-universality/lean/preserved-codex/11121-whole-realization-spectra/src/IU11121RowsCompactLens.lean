import IU11121RowsSectionTransfer
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

theorem compact_lens (std : StandardApp V) (sp : Space V L Z) (sz : V.sub S Z)
    (cnt : V.AtMost J V.omega) (mh : V.Map h J L)
    (test : ∀ K, FiniteSubset V.toSets K J →
      ∃ w, V.mem w S ∧ ∀ i, V.mem i K → V.app w (V.app h i) = V.app x i) :
    ∃ w, V.mem w Z ∧ Adherent V L S w ∧ ∀ i, V.mem i J → V.app w (V.app h i) = V.app x i := by
  obtain ⟨F,win⟩ := finite_windows cnt
  obtain ⟨R,rr⟩ := V.relate V.omega Z (push S (push F (push h (V.env x))))
    (fun z => V.mem (z 1) (z 2) ∧ ∀ i, V.mem i (V.app (z 3) (z 0)) →
      V.app (z 1) (V.app (z 4) i) = V.app (z 5) i) (by solveTree11121 std)
  change V.Rel V.omega Z R (fun n w => V.mem w S ∧ ∀ i, V.mem i (V.app F n) →
    V.app w (V.app h i) = V.app x i) at rr
  obtain ⟨G,pf,cof⟩ := cofinal_ultra rr (by
    intro n mn
    obtain ⟨w,mw,eq⟩ := test _ (win.2.1 _ mn)
    exact ⟨w,sz _ mw,mw,eq⟩)
  obtain ⟨w,mw,sel⟩ := point sp pf
  refine ⟨w,mw,?_,?_⟩
  · intro K fin
    obtain ⟨D,md,agree⟩ := finite_test sp pf.1 mw sel fin
    obtain ⟨_,t,_,_,_,⟨mt,_⟩,td⟩ := cof _ md _ V.laws.infinity.1.1
    exact ⟨t,mt,agree _ td⟩
  intro i mi
  have fi : FiniteSubset V.toSets (V.singleton i) J :=
    Forcing.finite_singleton V.laws mi
  obtain ⟨n,mn,high⟩ := win.2.2 _ fi
  obtain ⟨D,md,agree⟩ := sel _ (mh.2 _ mi).1
  obtain ⟨j,t,mj,nj,_,⟨_,eq⟩,td⟩ := cof _ md _ mn
  exact (agree _ td).symm.trans (eq _ (high _ mj nj _ ((singleton_iff V.laws _ _).mpr rfl)))

def LensImage (V : ZFCModel.{0}) (X p S B : V.obj) :=
  ∀ u, V.mem u B ↔ V.mem u X ∧ ∃ w, V.mem w S ∧ V.app p w = u

theorem lens_image (std : StandardApp V) (V₀ : V.obj) (p S : V.obj) :
    ∃ B, LensImage V V₀ p S B :=
  V.cut V₀ (push S (V.env p))
    (fun z => ∃ w, V.mem w (z 1) ∧ V.app (z 2) w = z 0) (by solveTree11121 std)

end
end IU11121.Spectra.FreshRows
