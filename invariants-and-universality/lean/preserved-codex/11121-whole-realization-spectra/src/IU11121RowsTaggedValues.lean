import IU11121RowsTaggedColumn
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

theorem TaggedColumn.read (P : Presentation O) (gen : Generic O G₀)
    (valid : ∀ w, V.mem w D → Supported V J w)
    (tag : TaggedColumn V P.carrier i D T) (a b : gen.Domain) :
    (extension P gen).atPair (gen.name T) a b ↔
      ∃ w v x, V.mem w D ∧ Forcing.Prefix V.toSets w i v ∧ v ∈ G₀ ∧
        V.atPair w i x ∧ check P gen w = a ∧ gen.name x = b := by
  let M := extension P gen
  refine (gen.members (M.ordered a b) T).trans ?_
  constructor
  · rintro ⟨u,t,gt,ut,ev⟩
    obtain ⟨w,mw,p,x,c,y,pw,wx,ca,e,k⟩ := tag.1 _ ut
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) k
    have val := (e.eval P gen).symm.trans ev
    have eq := ordered_inj (M:=M) val
    exact ⟨w,_,x,mw,pw,gt,wx,(check_eq P gen ca).trans eq.1,eq.2⟩
  rintro ⟨w,v,x,mw,pv,gv,wx,rfl,rfl⟩
  obtain ⟨z,mz,p,t,c,u,pw,wt,ca,e,rfl⟩ := tag.2 w mw ⟨_,wx⟩
  obtain rfl := unique_prefix V.laws pv pw
  obtain rfl := ((valid _ mw).eval wx).symm.trans ((valid _ mw).eval wt)
  refine ⟨_,_,gv,mz,?_⟩
  rw [check_eq P gen ca]
  exact e.eval P gen

theorem TaggedColumn.projects (P : Presentation O) (gen : Generic O G₀)
    (valid : ∀ w, V.mem w D → Supported V J w)
    (tag : TaggedColumn V P.carrier i D T)
    (col : ProjectedColumn V D i U) (b : gen.Domain) :
    gen.mem b (gen.name U) ↔
      ∃ a, (extension P gen).mem a (check P gen D) ∧
        (extension P gen).atPair (gen.name T) a b := by
  rw [col.read]
  constructor
  · rintro ⟨w,v,x,mw,pv,gv,wx,rfl⟩
    exact ⟨_,((ground_change P gen).mem _ _).mpr mw,(tag.read P gen valid _ _).mpr
      ⟨w,v,x,mw,pv,gv,wx,rfl,rfl⟩⟩
  rintro ⟨a,_,h⟩
  obtain ⟨w,v,x,mw,pv,gv,wx,_,rfl⟩ := (tag.read P gen valid a b).mp h
  exact ⟨w,v,x,mw,pv,gv,wx,rfl⟩

end
end IU11121.Spectra.FreshRows
