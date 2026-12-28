import IU11121RowsReadRun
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

theorem guarded_eventual (bc : BaseChange V W ι)
    {Φ N p : W.obj} {seq : Iℕ V → W.obj}
    (cp : Condition W.toSets κ Φ N p)
    (cs : ∀ a, Condition W.toSets κ Φ N (seq a))
    (h : ∀ a : Iℕ V, Guarded W p (seq a) (ι a.val))
    (x : W.obj) (mx : W.mem x p) :
    ∃ k : Iℕ V, ∀ a : Iℕ V, k ≤ a → W.mem x (seq a) := by
  obtain ⟨S,r,tp,_⟩ := cp
  obtain ⟨_,mp⟩ := tp.1
  obtain ⟨s,ms,rfl⟩ := mp.1 _ mx
  obtain ⟨_,_,k,n,g,P,c,_,cr,_⟩ := tp.2.2 _ ms
  obtain ⟨m,mm,eq⟩ := bc.naturals cr.1
  let u : Iℕ V := ⟨m,mm⟩
  refine ⟨u+1,?_⟩
  intro a le
  have ne : ¬ W.sub (ι a.val) n := by
    rw [← eq,bc.sub]
    exact fun e => (not_le.mpr (step_le.mp le)) (ProductSpace.N.sub.mpr e)
  have e := ((h a).2 _ _ _ _ _ _ (mp.2 _ ms).2 c).resolve_right ne
  obtain ⟨v,sv⟩ := ((h a).1 s ⟨_,(mp.2 _ ms).2⟩).1
  rw [e]
  obtain ⟨_,_,tr,_⟩ := cs a
  obtain ⟨_,ma⟩ := tr.1
  exact (ma.2 _ (pair_domain ma sv).1).2

end
end IU11121.Spectra.FreshRows
