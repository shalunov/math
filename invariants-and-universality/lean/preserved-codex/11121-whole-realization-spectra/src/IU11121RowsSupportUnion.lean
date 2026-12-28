import IU11121RowsLowerChoice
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

def TotalSupport (V : ZFCModel.{0}) (F S : V.obj) :=
  ∀ i, V.mem i S ↔ ∃ p, V.mem p F ∧ Dom V.toSets p i

theorem support_union (sm : V.AtMost F V.omega)
    (valid : ∀ p, V.mem p F → Supported V J p) :
    ∃ S, V.sub S J ∧ V.AtMost S V.omega ∧ TotalSupport V F S := by
  obtain ⟨S,hs⟩ := V.cut J (V.env F) (fun z =>
    ∃ p, V.mem p (z 1) ∧ Dom V.toSets p (z 0)) (by unfold Dom; sets16410)
  have sub : V.sub S J := fun _ m => ((hs _).mp m).1
  have total : TotalSupport V F S := fun i => ⟨fun m => ((hs _).mp m).2,
    fun ⟨p,mp,h⟩ => (hs _).mpr ⟨(valid _ mp).dom h,p,mp,h⟩⟩
  refine ⟨S,sub,?_,total⟩
  obtain ⟨r,rr⟩ := V.relate F S (V.env V.omega) (fun z => Dom V.toSets (z 0) (z 1))
    (by unfold Dom; sets16410)
  apply cover_bound (r:=r) ⟨V.omega_card,.inl rfl⟩ sm
  · intro i mi
    obtain ⟨p,mp,h⟩ := (total _).mp mi
    exact ⟨p,mp,(rr.2 _ _ mp mi).mpr h⟩
  intro p mp B hb
  obtain ⟨X,Y,_,sx,mf⟩ := valid _ mp
  refine ZFCModel.trans ?_ sx
  apply sub_bound
  intro i mi
  obtain ⟨ms,pi⟩ := (hb i).mp mi
  obtain ⟨x,hx⟩ := (rr.2 _ _ mp ms).mp pi
  exact (pair_domain mf hx).1

def FamilyColumn (V : ZFCModel.{0}) (F i U : V.obj) :=
  ∀ x, V.mem x U ↔ ∃ p, V.mem p F ∧ V.atPair p i x

theorem family_column (V : ZFCModel.{0}) (F i : V.obj) :
    ∃ U, FamilyColumn V F i U := by
  obtain ⟨T,tr,m⟩ := ground_transitive_cover V F
  obtain ⟨U,k⟩ := V.cut T (push F (V.env i))
    (fun z => ∃ p, V.mem p (z 1) ∧ V.atPair p (z 2) (z 0)) (by sets16410)
  refine ⟨U,fun x => ⟨fun h => ((k _).mp h).2,?_⟩⟩
  rintro ⟨p,mp,h⟩
  exact (k _).mpr ⟨(parts_in_hull tr (tr _ (tr _ m _ mp) _ h)).2,p,mp,h⟩

end
end IU11121.Spectra.FreshRows
