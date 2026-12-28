import IU11121RowsTapeTally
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

theorem tape_count (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nd : Node V.toSets κ N r a)
    (ml : V.mem l V.omega) (al : V.sub a l)
    (sp : Space V K Y) (fin : FiniteSet V K)
    (cover : ∀ i j, V.mem i l → V.mem j (arity V.toSets κ N i) → V.atPair K i j)
    (ed : V.sub E D) (sub : V.sub D Y) (localD : RowLocal V Y D a)
    (hit : TapeSuccess V κ N p T B l E) :
    ∃ f g, AmbientCount V κ N p T B f g l ∧
      amountAt V f r = number V E ∧ amountAt V g r = number V D := by
  have ol := ord_mem V.omega_ord ml
  have fd := fin_sub (finite_space fin sp) sub
  have fe := fin_sub fd ed
  obtain ⟨f,fc⟩ := tape_counts std p T B fe
  obtain ⟨g,gc⟩ := tape_counts std p T V.empty fd
  have root (A : V.obj) : TapePart V p T A r A :=
    fun _ => (and_iff_left (tape_root tree _)).symm
  refine ⟨f,g,⟨fc.1,gc.1,?_,fun _ m => (fc.2 _ m).1,?_⟩,
    fc.value tree.2.1 (root E) (fun _ m => (hit _ m r a tree.2.1 nd (tape_root tree _) al).1),
    (gc.2 _ tree.2.1).2 (V.laws.empty_spec _) D (root D)⟩
  · intro s ms
    by_cases bad : V.mem s B
    · rw [(fc.2 _ ms).1 bad]
      exact ProductSpace.N.nonneg _
    obtain ⟨X,hx⟩ := tape_part std p T E s
    obtain ⟨Z,hz⟩ := tape_part std p T D s
    rw [(fc.2 _ ms).2 bad X hx,(gc.2 _ ms).2 (V.laws.empty_spec _) Z hz]
    apply (number_le (fin_sub fe (show V.sub X E from fun _ m => ((hx _).mp m).1))
      (fin_sub fd (show V.sub Z D from fun _ m => ((hz _).mp m).1))).mp
    exact sub_bound (fun _ m => (hz _).mpr ⟨ed _ ((hx _).mp m).1,((hx _).mp m).2⟩)
  intro s k n d P A F ms cell kl ch all
  have ak := length_sub nd (cell_data tree ms cell).1 (tree.2.2 _ ms).1
  have loc : RowLocal V Y D k := fun w x mw mx eq =>
    localD w x mw mx (fun _ _ _ m => eq _ _ _ (ak _ m))
  exact ⟨tape_tally std sc tree ol sp fe (join_sub (V:=V) ed sub) hit fc ms cell kl ch,
    fun _ m => tape_balance std sc tree sp fin sub loc gc ms cell
      (fun _ l => cover _ _ kl l) all ((ch _).mp m)⟩

theorem tape_refinement (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (norm : MinNorm V p T (1:Iℕ V).val)
    {k d : Iℕ V} (nd : Node V.toSets κ N r k.val) (large : 2*d ≤ internalExp 2 k)
    (live : ∀ l : Iℕ V, k ≤ l → ∃ K Y D E, Space V K Y ∧ FiniteSet V K ∧
      (∀ i j, V.mem i l.val → V.mem j (arity V.toSets κ N i) → V.atPair K i j) ∧
      V.sub E D ∧ V.sub D Y ∧ RowLocal V Y D k.val ∧ TapeSuccess V κ N p T B l.val E ∧
      0 < number V D ∧ number V D ≤ d * number V E) :
    ∃ q U, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ Disjoint V.toSets U B := by
  apply ambient_refinement std sc tree nn norm nd large
  intro j
  have le : k ≤ k+j := le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  obtain ⟨K,Y,D,E,sp,fin,cov,ed,sub,loc,hit,pos,lo⟩ := live _ le
  obtain ⟨f,g,ct,x,y⟩ := tape_count std sc tree nd (k+j).num (ProductSpace.N.sub.mp le)
    sp fin cov ed sub loc hit
  exact ⟨_,f,g,le,le_add_of_nonneg_left (ProductSpace.N.nonneg _),ct,
    by rwa [y],by rwa [x,y]⟩

end
end IU11121.Spectra.FreshRows
