import IU11121RowsEveryAge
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

theorem Records.at_age (re : Records D₀ book r X f g)
    (sc : Schedule D₀ book r X V.omega f)
    (ha : HasAge V f i α.val j) :
    Dom V.toSets (V.app g α.val) i ∧
      ∃ b : Iℕ V, α = b+1 ∧
        ∀ x y, V.atPair book.scales i (V.ordered x y) →
          ∀ mi : V.mem i J, ProtectStep D₀ i x y j (V.app g b.val) (V.app g α.val)
            (book.table.code i mi) (Forcing.kind V.toSets Z i) := by
  obtain ⟨F,h,a,S,B,e⟩ := re _ α.num
  have pair := (sc.age e).mp ha
  have mem := (pair_domain e.ages pair).1
  obtain ⟨b,eb⟩ := EntryData.previous (α:=α) e mem
  refine ⟨(e.listed.1 _).mp (e.active _ mem),b,eb,?_⟩
  obtain ⟨_,_,_,_,_,w⟩ := re _ b.num
  have lt : b < α := eb.symm ▸ lt_add_of_pos_right _ ProductSpace.N.one_pos
  obtain ⟨_,x',y',j',p',n',_,_,step⟩ := ((e.prior _ _ _ _ _ _ _
    (ProductSpace.N.lt.mp lt) w.entry).2 ((congrArg Subtype.val eb).trans (next_val b))).2 _ mem
  intro x y p mi
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) ((map_at book.mapped p).symm.trans
    (map_at book.mapped p'))
  obtain rfl := (map_at e.ages pair).symm.trans (map_at e.ages n')
  exact step

end
end IU11121.Spectra.FreshRows
