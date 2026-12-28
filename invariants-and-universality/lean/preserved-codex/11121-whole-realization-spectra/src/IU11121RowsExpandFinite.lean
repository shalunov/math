import IU11121RowsBranchFamily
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

theorem expanded_finite (tab : Patterns V A F X L Y)
    (fam : BranchFamily V A D L U)
    (rule : ∀ g, V.mem g L₁ → V.Map g (V.adjoin F i) A ∧ ∃ w, ExpandedBy V L U i g w) :
    FiniteSet V L₁ := by
  obtain ⟨B,fb,all⟩ := fam.bound tab.1
  obtain ⟨T,prod⟩ := V.cartesian L B
  obtain ⟨R,rr⟩ := V.relate L₁ T (push L (V.env i))
    (fun z => ∃ f x, z 1 = V.ordered f x ∧ V.mem f (z 2) ∧
      ExtendsAt V (z 0) f (z 3) x) (by unfold ExtendsAt;sets16410)
  apply finite_of_bound _ (finite_prod tab.1 fb prod)
  apply disjoint_codes rr
  · intro g mg
    obtain ⟨w,e⟩ := (rule g mg).2
    obtain ⟨f,x,mf,k,v⟩ := e.unpack fam
    exact ⟨_,(prod _).mpr ⟨f,x,mf,all f mf x w k,rfl⟩,f,x,rfl,mf,v⟩
  rintro g h _ mg mh _ ⟨f,x,rfl,mf,r⟩ ⟨a,y,eq,_,s⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  exact ExtendsAt.unique (tab.2.1 _ mf) (rule _ mg).1 (rule _ mh).1 r s

theorem expanded_opposed (tab : Patterns V A F X L Y)
    (fam : BranchFamily V A D L U) (mg : V.Map g (V.adjoin F i) A)
    (mh : V.Map h (V.adjoin F i) A) (eg : ExpandedBy V L U i g w)
    (eh : ExpandedBy V L U i h z) (ne : g ≠ h) : Opposed V g h := by
  obtain ⟨f,x,mf,t,u⟩ := eg.unpack fam
  obtain ⟨b,y,mb,r,v⟩ := eh.unpack fam
  by_cases eq : f = b
  · subst b
    obtain ⟨_,_,_,m,det⟩ := fam.2 f mf
    have xy : x ≠ y := by
      rintro rfl
      exact ne (ExtendsAt.unique (tab.2.1 _ mf) mg mh u v)
    exact ⟨i,x,y,u.2,v.2,det x y (pair_domain m t).1 (pair_domain m r).1 xy⟩
  obtain ⟨a,b,c,s,k,l⟩ := tab.2.2.2 _ _ mf mb eq
  exact ⟨a,b,c,u.1 _ s,v.1 _ k,l⟩

end
end IU11121.Spectra.FreshRows
