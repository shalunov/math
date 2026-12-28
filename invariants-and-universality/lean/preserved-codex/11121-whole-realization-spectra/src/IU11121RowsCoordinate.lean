import IU11121RowsProjectedFilter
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
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}
variable {ψ : Formula}

variable {st : V.obj → Forcing.Stage V.toSets}
variable {D₀ : MeasuredIteration V Z J}


theorem update_supported (sp : Supported V J p) (mi : V.mem i J) (x : V.obj) :
    ∃ s, Supported V J s ∧ V.atPair s i x ∧
      (∀ j, j ≠ i → ∀ y, V.atPair s j y ↔ V.atPair p j y) ∧
      ∀ j, Dom V.toSets p j → Dom V.toSets s j := by
  obtain ⟨A,X,sub,sm,mp⟩ := sp
  have top := (V.adjoin_iff A i i).mpr (.inr rfl)
  have here := (V.adjoin_iff X x x).mpr (.inr rfl)
  have take (j) (mj : V.mem j (V.adjoin A i)) (ne : j ≠ i) :=
    ((V.adjoin_iff _ _ _).mp mj).resolve_right ne
  obtain ⟨R,hR⟩ := V.relate (V.adjoin A i) (V.adjoin X x) (push i (push x (V.env p)))
    (fun z => (z 0 = z 2 ∧ z 1 = z 3) ∨ (¬z 0 = z 2 ∧ V.atPair (z 4) (z 0) (z 1)))
    (by sets16410)
  obtain ⟨s,ms,ev⟩ := select hR (by
    intro j mj
    by_cases ne : j = i
    · exact ⟨x,here,.inl ⟨ne,rfl⟩⟩
    have v := mp.2 _ (take _ mj ne)
    exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inl v.1),.inr ⟨ne,v.2⟩⟩)
  have read (j) (mj : V.mem j (V.adjoin A i)) :
      (j = i ∧ V.app s j = x) ∨ (j ≠ i ∧ V.atPair p j (V.app s j)) := ev _ mj
  have eq := ((read i top).resolve_right fun h => h.1 rfl).2
  have at' : V.atPair s i x := eq ▸ (ms.2 _ top).2
  have tail (j) (ne : j ≠ i) (y) : V.atPair s j y ↔ V.atPair p j y := by
    constructor
    · intro m
      rw [← map_at ms m]
      exact ((read j (pair_domain ms m).1).resolve_left fun h => ne h.1).2
    intro m
    have mj := (V.adjoin_iff A i j).mpr (.inl (pair_domain mp m).1)
    have e := map_at mp ((read j mj).resolve_left fun h => ne h.1).2
    rw [← map_at mp m,e]
    exact (ms.2 _ mj).2
  refine ⟨s,⟨_,_,?_,add_small sm i,ms⟩,at',tail,?_⟩
  · intro j mj
    exact ((V.adjoin_iff _ _ _).mp mj).elim (sub _) fun e => e.symm ▸ mi
  rintro j ⟨y,m⟩
  by_cases e : j = i
  · exact e.symm ▸ (show Dom V.toSets s i from ⟨x,at'⟩)
  exact ⟨y,(tail j e y).mpr m⟩

theorem update_prefix (pre : Forcing.Prefix V.toSets p i u)
    (tail : ∀ j, j ≠ i → ∀ y, V.atPair s j y ↔ V.atPair p j y) :
    Forcing.Prefix V.toSets s i u := by
  intro z
  rw [pre]
  constructor
  · rintro ⟨m,j,v,mj,rfl⟩
    exact ⟨(tail j (fun e => not_self V i (e ▸ mj)) v).mpr m,j,v,mj,rfl⟩
  rintro ⟨m,j,v,mj,rfl⟩
  exact ⟨(tail j (fun e => not_self V i (e ▸ mj)) v).mp m,j,v,mj,rfl⟩

end
end IU11121.Spectra.FreshRows
