import IU11121RowsListTransport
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

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

theorem AgreesField.up_positive (ag : AgreesField V W ι X a a') (h : BaseChange V W ι)
    (std : StandardApp W) (law : Data V J X b c g μ) (law' : Data W (ι J) Z' b' c' g' μ')
    (cnt : V.AtMost J V.omega) (ma : V.Map a V.omega c) (ma' : W.Map a' W.omega c')
    (cl : CloseList V X a u S) (ds : CloseList W Z' a' (ι u) A₁)
    (pos : IU11121.Positive V.toSets b μ S) : IU11121.Positive W.toSets b' μ' A₁ := by
  obtain ⟨B,pb,_,clos,_⟩ := h.closed_positive std law law' cnt pos (cl.closed law ma).1
  have ma₁ := (ds.closed law' ma').2
  have sub : W.sub (ι S) A₁ := by
    intro y my
    obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp my
    exact (cl.contains h ag law.alg.1 law'.alg.1 ds (law.sub pos.1 _ mx)).mpr mx
  have inc : W.sub B A₁ := by
    intro x mx
    obtain ⟨m,n⟩ := (clos _).mp mx
    exact ds.near law' ma' sub m n
  refine ⟨ma₁,fun z => pb.2 (empty_bound (V:=W) ?_)⟩
  rw [← z]
  exact law'.mono pb.1 ma₁ inc

theorem AgreesField.down_positive (ag : AgreesField V W ι X a a') (h : BaseChange V W ι)
    (law : Data V J X b c g μ) (law' : Data W (ι J) Z' b' c' g' μ')
    (ma : V.Map a V.omega c) (ma' : W.Map a' W.omega c')
    (cl : CloseList V X a u S) (ds : CloseList W Z' a' (ι u) A₁)
    (pos : IU11121.Positive W.toSets b' μ' A₁) : IU11121.Positive V.toSets b μ S := by
  obtain ⟨U,p,mp,ip,up,dif,ev⟩ := cl.opened law ma
  obtain ⟨U',p',mp',ip',up',dif',ev'⟩ := ds.opened law' ma'
  have m := law.open_event (show Opens V c U from ⟨_,mp,ip,up⟩)
  have m' := law'.open_event (show Opens W c' U' from ⟨_,mp',ip',up'⟩)
  obtain ⟨q,mq,gap⟩ := gap_in_open h law law' m' dif' pos
  refine ⟨(cl.closed law ma).2,fun z => gap ?_⟩
  have eq : S = omitE V X U := V.laws.ext _ _ fun _ => (dif _).trans (onO _ _ _ _).symm
  rw [eq] at z
  rw [← (complement_zero_iff law.probability m).mp z] at mq
  have mpb : V.Map p V.omega b := ⟨mp.1,fun _ k => ⟨law.field (mp.2 _ k).1,(mp.2 _ k).2⟩⟩
  obtain ⟨n,mn,hit⟩ := (law.continuous mpb ip up _).mp mq
  have mn' := (h.nat _).mpr mn
  apply law'.mono (law'.field (mp'.2 _ mn').1) m'
    (fun x mx => (up' _).mpr ⟨_,mn',mx⟩) _
  refine h.local_lower law law' (mpb.2 _ mn).1 (mp'.2 _ mn').1 ?_ _ ((h.mem _ _).mpr hit)
  intro y my
  obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp my
  rw [ev' _ mn',h.app cl.1 mn,ag _ (cl.1.2 _ mn).1 _ (law.sub (mpb.2 _ mn).1 _ mx),
    ← ev _ mn]
  exact mx

end
end IU11121.Spectra.FreshRows
