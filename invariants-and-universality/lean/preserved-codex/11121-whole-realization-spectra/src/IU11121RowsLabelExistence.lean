import IU11121RowsLevelLabels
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

theorem TreeReads.labels (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (rd : TreeReads V κ Φ N q H)
    (tag : ∀ b, V.mem b H → ∃ a, V.mem a D ∧ V.atPair T a b) :
    ∃ k X F, FiniteSet V X ∧ V.Map F X D ∧ LevelLabels V κ Φ N q T k X F := by
  obtain ⟨U,r,tr,l,B,ml,sub,_,read⟩ := rd
  obtain ⟨j,nr⟩ := labelled tr tr.2.1
  let a : Iℕ V := ⟨l,ml⟩
  let b : Iℕ V := ⟨j,nr.1⟩
  let k := a + b
  have lk : V.sub l k.val := ProductSpace.N.sub.mp
    (show a ≤ a+b from le_add_of_nonneg_right (ProductSpace.N.nonneg b))
  have jk : V.sub j k.val := ProductSpace.N.sub.mp
    (show b ≤ a+b from le_add_of_nonneg_left (ProductSpace.N.nonneg a))
  obtain ⟨X,m⟩ := V.cut U (push N (V.env k.val))
    (fun z => Node V.toSets κ (z 1) (z 0) (z 2)) (codeNode std κ 1 0 2)
  obtain ⟨A,fin,bound⟩ := node_height_bound sc (k+1)
  have fx : FiniteSet V X := by
    apply finite_of_bound _ fin
    apply sub_bound
    intro x mx
    exact bound κ x k.val ((m _).mp mx).2
      (ProductSpace.N.lt.mp (show k < k+1 from lt_add_of_pos_right _ ProductSpace.N.one_pos))
  obtain ⟨R,rr⟩ := V.relate X D (push T (push Φ (push N (V.env q))))
    (fun z => ∃ b, V.atPair (z 2) (z 1) b ∧
      BranchRule V κ (z 3) (z 4) (z 5) (z 0) b)
    (by apply ZFCModel.D.some;apply ZFCModel.D.both;apply ZFCModel.D.atPair;apply branchRuleD std)
  obtain ⟨F,mf,ev⟩ := select rr (by
    intro x mx
    obtain ⟨u,nu⟩ := (m _).mp mx
    obtain ⟨w,mw,_,val⟩ := read _ _ u nu lk
    obtain ⟨y,my,t⟩ := tag _ (sub _ mw)
    exact ⟨_,my,_,t,val⟩)
  refine ⟨k.val,X,F,fx,mf,k.num,⟨U,r,j,tr,nr,jk,m⟩,?_⟩
  intro x w u
  have mx := (pair_domain mf u).1
  obtain rfl := map_at mf u
  exact ev _ mx

end
end IU11121.Spectra.FreshRows
