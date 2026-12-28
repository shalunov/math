import IU11121RowsNormalGround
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

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

theorem split_above (split : Forcing.Split V.toSets Z) (ma : V.mem a V.omegaTwo) :
    ∃ i, V.mem i Z ∧ V.mem a i := by
  obtain ⟨C,h⟩ := V.cut V.omegaTwo (V.env a) (fun s => V.mem (s 1) (s 0)) (by sets16410)
  have c (x) : V.mem x C ↔ V.mem x V.omegaTwo ∧ V.mem a x := h _
  have ord := V.laws.omegaTwo_spec.1.1
  have cc : Forcing.Club V.toSets V.omegaTwo C := by
    refine ⟨fun _ m => ((c _).mp m).1,?_,?_⟩
    · intro x mx
      have s (y) (my : V.mem y V.omegaTwo) (ay : a = y ∨ V.mem a y) (xy : x = y ∨ V.mem x y) :
          ∃ j, V.mem j C ∧ V.mem x j :=
        ⟨_,(c _).mpr ⟨internal_limit (second_infinite V) my,(V.mem_succ _ _).mpr ay.symm⟩,
          (V.mem_succ _ _).mpr xy.symm⟩
      rcases ord.2.2 _ _ ma mx with e|e|e
      · exact s x mx (.inl e) (.inl rfl)
      · exact s x mx (.inr e) (.inl rfl)
      exact s a ma (.inl rfl) (.inr e)
    intro i mi ne t
    obtain ⟨x,mx⟩ := inhabited_of_ne (V := V) ne
    obtain ⟨y,my,m,_⟩ := t x mx
    exact (c i).mpr ⟨mi,(ord_mem ord mi).1 _ m _ ((c _).mp my).2⟩
  obtain ⟨i,mi,mz⟩ := (split.2.2 _ cc).1
  exact ⟨i,mz,((c i).mp mi).2⟩

theorem ActiveTags.size {book : ScaleBook it}
    (tags : ActiveTags it book φ B A V.omegaTwo L) (gch : V.GCH) (alph : StemAlphabet V A) :
    V.AtMost L V.omegaTwo := by
  obtain ⟨r,h⟩ := V.relate V.omegaTwo L (push V.omegaTwo (push book.conditions
    (push book.edges (push it.presentation.carrier (push B (V.env A))))))
    (fun e => IndexedTag V φ (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 0) (e 1))
    (by apply indexedTagD)
  apply cover_bound (r := r) (second_infinite V) (V.refl_bound _)
  · intro z mz
    obtain ⟨K,mk,t⟩ := (tags _).mp mz
    exact ⟨K,mk,(h.2 _ _ mk mz).mpr t⟩
  intro K mk Y hy
  have cat : TagCatalogue V φ V.omegaTwo book.conditions book.edges it.presentation.carrier B A K Y := by
    intro z
    refine (hy _).trans ⟨fun m => (h.2 _ _ mk m.1).mp m.2,fun t => ?_⟩
    have mz := (tags z).mpr ⟨K,mk,t⟩
    exact ⟨mz,(h.2 _ _ mk mz).mpr t⟩
  exact ZFCModel.trans (cat.small gch mk alph.1)
    (sub_bound (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1))

end
end IU11121.Spectra.FreshRows
