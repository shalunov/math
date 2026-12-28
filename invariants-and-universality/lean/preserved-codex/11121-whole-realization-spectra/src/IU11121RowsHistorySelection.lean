import IU11121RowsRankBoxes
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
variable {L₀ : GroundStep V} {σ : ℕ → V.obj}


def BoundedStep (V : ZFCModel.{0}) (L : GroundStep V) : GroundStep V :=
  fun z i f y => L (fun n => z (n+1)) i f y ∧ ∃ B, V.atPair (z 0) i B ∧ V.mem y B

theorem boundedStepD (d : StepCode V L₀) : StepCode V (BoundedStep V L₀) := by
  intro ι i f y
  apply D.both (d (fun n => ι (n+1)) i f y)
  exact D.some ((D.atPair V (ι 0+1) (i+1) 0).both (D.atom V (y+1) 0))

def LookupRule (V : ZFCModel.{0}) : GroundStep V :=
  fun z i h y => V.atPair (z 0) (V.ordered i h) y ∨
    ((¬ ∃ x, V.atPair (z 0) (V.ordered i h) x) ∧ y = z 1)

theorem lookupD (V : ZFCModel.{0}) : StepCode V (LookupRule V) := by
  intro ι i h y
  have term := tOrdered (tIndex V i) (tIndex V h)
  have term' := tOrdered (tIndex V (i+1)) (tIndex V (h+1))
  apply D.either (liftatPair (tIndex V (ι 0)) term (tIndex V y))
  apply D.both _ (D.equal V y (ι 1))
  apply D.neg
  apply D.some
  exact liftatPair (tIndex V (ι 0+1)) term' (tIndex V 0)

theorem lookup_functional (mt : V.Map t X Y) :
    FunctionalStep V (LookupRule V) (push t (V.env V.empty)) := by
  intro i h
  by_cases ex : ∃ y, V.atPair t (V.ordered i h) y
  · obtain ⟨y,k⟩ := ex
    refine ⟨y,.inl k,?_⟩
    rintro z (u|⟨no,_⟩)
    · exact (map_at mt (show V.atPair t (V.ordered i h) z from u)).symm.trans (map_at mt k)
    exact (no ⟨_,k⟩).elim
  exact ⟨V.empty,.inr ⟨ex,rfl⟩,fun z v => (v.resolve_left (fun k => ex ⟨z,k⟩)).2⟩

theorem history_selector (d : StepCode V L₀) (e : ℕ → V.obj) (ord : V.Ordinal J) (U : V.obj) :
    ∃ t X Y, V.Map t X Y ∧
      ∀ i, V.mem i J → ∀ h, V.Map h i U → (∃ y, L₀ e i h y) →
        ∀ y, LookupRule V (push t (V.env V.empty)) i h y → L₀ e i h y := by
  obtain ⟨D₀,dp⟩ := V.cartesian J U
  obtain ⟨C,cp⟩ := V.cartesian J (V.power D₀)
  let rel : GroundRelation V := fun z w y =>
    ∃ i f, w = V.ordered i f ∧ L₀ z i f y
  have cr : InternallyCodedRelation V rel := by
    intro ι w y
    unfold rel
    apply D.some
    apply D.some
    exact (D.orderedEq V (w+2) 1 0).both (d (fun n => ι n+2) 1 0 (y+2))
  obtain ⟨X,hX⟩ := V.cut C e (fun z => ∃ y, rel (fun n => z (n+1)) (z 0) y)
    (D.some (cr (fun n => n+2) 1 0))
  obtain ⟨Y,t,mt,v⟩ := witness_function cr e (A:=X) fun _ m => ((hX _).mp m).2
  refine ⟨t,X,Y,mt,?_⟩
  intro i mi h mh ex y val
  have sub : V.sub i J := ord.1 _ mi
  have bound : V.mem h (V.power D₀) := by
    apply (V.laws.power_spec _ _).mpr
    intro z mz
    obtain ⟨j,mj,rfl⟩ := mh.1 _ mz
    exact (product_entry dp _ _).mpr ⟨sub _ mj,(mh.2 _ mj).1⟩
  have m : V.mem (V.ordered i h) X := by
    obtain ⟨a,ok⟩ := ex
    exact (hX _).mpr ⟨(product_entry cp _ _).mpr ⟨mi,bound⟩,a,i,h,rfl,ok⟩
  obtain ⟨j,f,eq,ok⟩ := v _ m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  have at' : V.atPair t (V.ordered i h) y :=
    val.resolve_right fun no => no.1 ⟨_,(mt.2 _ m).2⟩
  exact (map_at mt at') ▸ ok

end
end IU11121.Spectra.FreshRows
