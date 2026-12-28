import IU11121RowsTapeSlice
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

def BelowCut (V : ZFCModel.{0}) (A k : V.obj) :=
  ∀ z, V.mem z A → ∃ i j, V.mem i k ∧ z = V.ordered i j

theorem tape_early (pr : V.Product V.omega V.omega J)
    (fin : FiniteSubset V.toSets A J) : ∃ b : Iℕ V, BelowCut V A b.val := by
  obtain ⟨R,rr⟩ := V.relate A V.omega (V.env J)
    (fun z => ∃ y, z 0 = V.ordered (z 1) y) (by sets16410)
  obtain ⟨h,mh,ev⟩ := select rr (by
    intro z m
    obtain ⟨i,j,mi,_,eq⟩ := (pr _).mp (fin.1 _ m)
    exact ⟨i,mi,j,eq⟩)
  obtain ⟨b,bd⟩ := numeric_image_bound fin.2 mh
  exact ⟨b,fun z m => ⟨_,_,bd _ m,(ev _ m).choose_spec⟩⟩

theorem clipped_cut (sc : Scale V.toSets Φ N) (sq : V.Product V.omega V.omega J)
    (κ : Measured.Kind) (k : Iℕ V) (fin : FiniteSubset V.toSets A J)
    (early : BelowCut V A k.val) :
    ∃ K, FiniteSubset V.toSets K J ∧ V.sub A K ∧ TapeCut V κ N K k.val ∧ BelowCut V K k.val := by
  obtain ⟨L,fl,sub,cov⟩ := tape_cut sc sq κ k fin
  obtain ⟨K,h⟩ := V.cut L (V.env k.val) (fun z => ∃ i j, V.mem i (z 1) ∧ z 0 = V.ordered i j)
    (by sets16410)
  have kl : V.sub K L := fun _ m => ((h _).mp m).1
  exact ⟨K,⟨join_sub (V:=V) kl fl.1,fin_sub fl.2 kl⟩,fun _ m => (h _).mpr ⟨sub _ m,early _ m⟩,
    fun i j a b => (h _).mpr ⟨cov i j a b,i,j,a,rfl⟩,fun _ m => ((h _).mp m).2⟩

theorem more_witness (P : Data V J Z b c g μ) (more : MoreInside V μ A D) :
    ∃ x, V.mem x D ∧ V.mem x A := by
  obtain ⟨s,t,cap,_,no⟩ := more
  have ne : s ≠ V.empty := by
    intro eq
    apply no
    rw [eq,P.empty]
    exact fun x m => (V.laws.empty_spec x m).elim
  obtain ⟨x,m⟩ := inhabited_of_ne ne
  exact ⟨x,(cap _).mp m⟩

theorem table_local (sp : Space V K Y) (uk : V.sub U K)
    (early : BelowCut V U k) (ma : V.Map a U V.two) (cy : Cylinder V.toSets Z U a D)
    (sz : Space V J Z) (kj : V.sub K J) (tab : Table V K D A) : RowLocal V Y A k := by
  have move (x y) (mx : V.mem x Y) (my : V.mem y Y) (eq : BelowRow V k x y)
      (m : V.mem x A) : V.mem y A := by
    obtain ⟨_,w,mw,xw⟩ := (tab _).mp m
    obtain ⟨mz,h⟩ := (cy _).mp mw
    have ax : V.sub a x := by
      apply (graph_sub ma ((sp _).mp mx) uk).mpr
      intro i mi
      exact (((graph_sub ((sp _).mp mx) ((sz _).mp mz) kj).mp xw) _ (uk _ mi)).symm.trans (h _ mi)
    obtain ⟨v,mv,e⟩ := pad kj ((sp _).mp my)
    have yv := (graph_sub ((sp _).mp my) mv kj).mpr (fun _ t => (e _ (kj _ t)).1 t)
    refine (tab _).mpr ⟨(sp _).mp my,_,(cy _).mpr ⟨(sz _).mpr mv,?_⟩,yv⟩
    intro z mz
    obtain ⟨i,j,mij,rfl⟩ := early _ mz
    exact map_at mv (yv _ ((eq i j _ mij).mp (ax _ (ma.2 _ mz).2)))
  exact fun x y mx my e => ⟨move _ _ mx my e,move _ _ my mx (fun _ _ _ m => (e _ _ _ m).symm)⟩

end
end IU11121.Spectra.FreshRows
