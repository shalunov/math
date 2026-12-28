import IU11121RowsPatternValue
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

def ExtendsAt (V : ZFCModel.{0}) (g f i x : V.obj) :=
  V.sub f g ∧ V.atPair g i x

theorem extend_pattern (mf : V.Map f F A) (off : ¬ V.mem i F) (mx : V.mem x A) :
    ∃ g, V.Map g (V.adjoin F i) A ∧ ExtendsAt V g f i x := by
  obtain ⟨R,hR⟩ := V.relate (V.adjoin F i) A (push i (push x (V.env f)))
    (fun z => (z 0 = z 2 ∧ z 1 = z 3) ∨ V.atPair (z 4) (z 0) (z 1)) (by sets16410)
  obtain ⟨g,mg,ev⟩ := select hR (by
    intro j mj
    rcases (V.adjoin_iff _ _ _).mp mj with m|rfl
    · exact ⟨_,(mf.2 _ m).1,.inr (mf.2 _ m).2⟩
    exact ⟨_,mx,.inl ⟨rfl,rfl⟩⟩)
  refine ⟨g,mg,?_,?_⟩
  · intro z mz
    obtain ⟨j,mj,rfl⟩ := mf.1 _ mz
    have m := (V.adjoin_iff _ _ _).mpr (Or.inl mj : V.mem j F ∨ j = i)
    have k : V.atPair f j (V.app g j) := (ev j m).resolve_left fun h =>
      off ((show j = i from h.1) ▸ mj)
    rw [map_at mf k]
    exact (mg.2 _ m).2
  have m := (V.adjoin_iff _ _ _).mpr (Or.inr rfl : V.mem i F ∨ i = i)
  have eq : V.app g i = x := ((ev _ m).resolve_right fun h => off (pair_domain mf h).1).2
  rw [← eq]
  exact (mg.2 _ m).2

theorem ExtendsAt.unique (mf : V.Map f F A)
    (mg : V.Map g (V.adjoin F i) A) (mh : V.Map h (V.adjoin F i) A)
    (eg : ExtendsAt V g f i x) (eh : ExtendsAt V h f i x) : g = h := by
  apply V.map_ext mg mh
  intro j mj
  rcases (V.adjoin_iff _ _ _).mp mj with m|rfl
  · have w := (mf.2 _ m).2
    exact (map_at mg (eg.1 _ w)).trans (map_at mh (eh.1 _ w)).symm
  exact (map_at mg eg.2).trans (map_at mh eh.2).symm

theorem ExtendsAt.parent (mf : V.Map f F A) (mh : V.Map h F A)
    (mg : V.Map g (V.adjoin F i) A)
    (eg : ExtendsAt V g f i x) (eh : ExtendsAt V g h i y) : f = h ∧ x = y := by
  refine ⟨V.map_ext mf mh ?_,(map_at mg eg.2).symm.trans (map_at mg eh.2)⟩
  intro j mj
  exact (map_at mg (eg.1 _ (mf.2 _ mj).2)).symm.trans (map_at mg (eh.1 _ (mh.2 _ mj).2))

theorem ExtendsAt.shows (mf : V.Map f F A) (mg : V.Map g (V.adjoin F i) A)
    (eg : ExtendsAt V g f i x) (old : Shows D₀ book p f) (fresh : SeesStem D₀ book p i x) :
    Shows D₀ book p g := by
  intro j y jy
  rcases (V.adjoin_iff _ _ _).mp (pair_domain mg jy).1 with m|rfl
  · have k := (mf.2 _ m).2
    rw [← map_at mg jy,map_at mg (eg.1 _ k)]
    exact old _ _ k
  rw [← map_at mg jy,map_at mg eg.2]
  exact fresh

end
end IU11121.Spectra.FreshRows
