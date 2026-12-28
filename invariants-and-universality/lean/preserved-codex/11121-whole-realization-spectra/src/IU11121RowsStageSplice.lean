import IU11121RowsRefinementRule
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

theorem stage_splice (sp : Supported V J p) (sr : Supported V i r) (sub : V.sub i J)
    (dom : ∀ j, V.mem j i → Dom V.toSets p j → Dom V.toSets r j) :
    ∃ s, Supported V J s ∧ Forcing.Prefix V.toSets s i r ∧
      (∀ j, ¬V.mem j i → ∀ x, V.atPair s j x ↔ V.atPair p j x) ∧
      ∀ j, Dom V.toSets p j → Dom V.toSets s j := by
  obtain ⟨A,X,aj,smA,mp⟩ := sp
  obtain ⟨B,Y,bi,smB,mr⟩ := sr
  obtain ⟨L,subL,smL,un⟩ := exact_union aj (fun _ m => sub _ (bi _ m)) smA smB
  let U := V.sUnion (V.pair X Y)
  have left : V.sub X U := fun _ m =>
    (V.laws.union_spec _ _).mpr ⟨X,(V.laws.pair_spec _ _ _).mpr (.inl rfl),m⟩
  have right : V.sub Y U := fun _ m =>
    (V.laws.union_spec _ _).mpr ⟨Y,(V.laws.pair_spec _ _ _).mpr (.inr rfl),m⟩
  obtain ⟨T,hT⟩ := V.relate L U (push i (push r (V.env p)))
    (fun z => (V.mem (z 0) (z 2) ∧ V.atPair (z 3) (z 0) (z 1)) ∨
      (¬ V.mem (z 0) (z 2) ∧ V.atPair (z 4) (z 0) (z 1))) (by sets16410)
  obtain ⟨s,ms,read⟩ := select hT (by
    intro j mj
    by_cases h : V.mem j i
    · have jb : V.mem j B := by
        rcases (un _).mp mj with a|b
        · obtain ⟨_,g⟩ := dom _ h ⟨_,(mp.2 _ a).2⟩
          exact (pair_domain mr g).1
        exact b
      exact ⟨_,right _ (mr.2 _ jb).1,.inl ⟨h,(mr.2 _ jb).2⟩⟩
    have ja := ((un _).mp mj).resolve_right fun b => h (bi _ b)
    exact ⟨_,left _ (mp.2 _ ja).1,.inr ⟨h,(mp.2 _ ja).2⟩⟩)
  have take (j) (mj : V.mem j L) :
      (V.mem j i ∧ V.atPair r j (V.app s j)) ∨
      (¬ V.mem j i ∧ V.atPair p j (V.app s j)) := read j mj
  have pre : Forcing.Prefix V.toSets s i r := by
    intro z
    constructor
    · intro mz
      obtain ⟨j,mj,rfl⟩ := mr.1 _ mz
      have ml := (un _).mpr (.inr mj)
      have eq := map_at mr ((take j ml).resolve_right fun n => n.1 (bi _ mj)).2
      rw [eq]
      exact ⟨(ms.2 _ ml).2,j,_,bi _ mj,rfl⟩
    rintro ⟨m,j,x,mj,rfl⟩
    have k : V.atPair s j x := m
    rw [← map_at ms k]
    exact ((take j (pair_domain ms k).1).resolve_right fun n => n.1 mj).2
  have tail (j) (n : ¬V.mem j i) (x) : V.atPair s j x ↔ V.atPair p j x := by
    constructor
    · intro h
      rw [← map_at ms h]
      exact ((take j (pair_domain ms h).1).resolve_left fun m => n m.1).2
    intro h
    have ml := (un _).mpr (.inl (pair_domain mp h).1)
    have eq := map_at mp ((take j ml).resolve_left fun m => n m.1).2
    rw [← map_at mp h,eq]
    exact (ms.2 _ ml).2
  refine ⟨s,⟨_,_,subL,smL,ms⟩,pre,tail,?_⟩
  intro j h
  by_cases m : V.mem j i
  · exact (prefix_dom pre).mp (dom _ m h) |>.1
  obtain ⟨x,e⟩ := h
  exact ⟨x,(tail _ m _).mpr e⟩

theorem room_grows (first : NameRoom V p H B) (second : NameRoom V q X Y)
    (m : V.mem H X) : V.sub B Y := by
  obtain ⟨_,_,T,prod,code⟩ := first
  obtain ⟨tr,_,U,prod',code'⟩ := second
  intro n mn
  apply (code' n).mpr
  intro z mz
  obtain ⟨x,y,mx,my,rfl⟩ := (prod _).mp ((code _).mp mn _ mz)
  exact (product_entry prod' _ _).mpr ⟨tr _ m _ mx,tr _ m _ my⟩

end
end IU11121.Spectra.FreshRows
