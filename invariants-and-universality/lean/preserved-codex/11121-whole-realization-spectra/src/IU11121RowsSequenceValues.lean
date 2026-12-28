import IU11121RowsCalibrationTable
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

theorem evaluate_sequence (P : Presentation O) (g₀ : Generic O G₀)
    (mf : V.Map f A B) :
    ∃ y r, (extension P g₀).Map y (check P g₀ A) r ∧
      ∀ i, V.mem i A → (extension P g₀).app y (check P g₀ i) = g₀.name (V.app f i) := by
  let W := extension P g₀
  let j := check P g₀
  have bc := ground_change P g₀
  obtain ⟨v,r,mv,hv⟩ := IU11121.Extension.evaluation_map P g₀ B
  change W.Map v (j B) r at mv
  obtain ⟨R,rr⟩ := W.relate (j A) r (push (j f) (W.env v))
    (fun z => ∃ x, W.atPair (z 2) (z 0) x ∧ W.atPair (z 3) x (z 1)) (by sets16410)
  have m := bc.map mf
  obtain ⟨y,my,ev⟩ := select rr (by
    intro x mx
    exact ⟨_,(mv.2 _ (m.2 _ mx).1).1,_,(m.2 _ mx).2,(mv.2 _ (m.2 _ mx).1).2⟩)
  refine ⟨y,r,my,?_⟩
  intro i mi
  obtain ⟨x,ex,ey⟩ := ev _ ((bc.mem _ _).mpr mi)
  have eq := (map_at m ex).symm.trans (bc.app mf mi)
  subst x
  exact (map_at mv ey).symm.trans (hv _ (mf.2 _ mi).1)

theorem delayed_sequence (mf : V.Map f V.omega A) (α : Iℕ V)
    (present : ∀ n : Iℕ V, Dom V.toSets (V.app f (α+n).val) i)
    (bounded : ∀ n : Iℕ V, ∀ y, V.atPair (V.app f n.val) i y → V.mem y B)
    (exactAt : ∀ n : Iℕ V, Supported V J (V.app f n.val)) :
    ∃ h, V.Map h V.omega B ∧
      ∀ n : Iℕ V, V.app h n.val = V.app (V.app f (α+n).val) i := by
  obtain ⟨R,rr⟩ := V.relate V.omega B (push α.val (push f (V.env i)))
    (fun z => ∃ k p, NatAdd V.toSets (z 2) (z 0) k ∧ V.atPair (z 3) k p ∧
      V.atPair p (z 4) (z 1)) (by
        repeat' first | apply codeNatAdd | apply D.atPair | apply D.some | apply D.both)
  obtain ⟨h,mh,ev⟩ := select rr (by
    intro k mk
    let n : Iℕ V := ⟨k,mk⟩
    have h := (exactAt _).at (present n)
    exact ⟨_,bounded (α+n) _ h,_,_,plus_spec α n,(mf.2 _ (α+n).num).2,h⟩)
  refine ⟨h,mh,?_⟩
  intro n
  obtain ⟨k,p,e,u,v⟩ := ev _ n.num
  obtain rfl := (add_iff (A:=α) (B:=n)).mp e
  obtain rfl := map_at mf u
  exact ((exactAt (α+n)).eval v).symm

end
end IU11121.Spectra.FreshRows
