import IU11121RowsRootRestriction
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

theorem slice_truncation (rs : RootSlice V T p s U q) (tr : Truncation V κ N p T f b l) :
    ∃ a, Truncation V κ N q U a b l ∧ ∀ v, V.mem v U → V.app a v = V.app f v := by
  obtain ⟨a,ma,ev⟩ := restrict_map tr.1 (show V.sub U T from fun _ m => ((rs.1 _).mp m).1)
  refine ⟨a,⟨ma,tr.2.1,tr.2.2.1,?_,?_⟩,ev⟩
  · intro v mv
    rw [ev _ mv]
    exact tr.2.2.2.1 _ ((rs.1 _).mp mv).1
  intro u k n g P mu cell mk h chk
  obtain ⟨D,S,dc,cs,A,pr,bd⟩ := tr.2.2.2.2 _ _ _ _ _ ((rs.1 _).mp mu).1
    ((slice_cell rs mu).mp cell) mk _ chk
  refine ⟨D,S,dc,?_,A,?_,bd⟩
  · intro z
    rw [cs]
    constructor
    · rintro ⟨v,i,ch,gv,mi,rfl⟩
      have cu := (slice_child rs mu).mpr ch
      exact ⟨v,i,cu,gv,(ev v cu.1).symm ▸ mi,rfl⟩
    rintro ⟨v,i,ch,gv,mi,rfl⟩
    exact ⟨v,i,(slice_child rs mu).mp ch,gv,(ev v ch.1) ▸ mi,rfl⟩
  rw [ev u mu]
  exact pr

theorem slice_sustains (rs : RootSlice V T p s U q) (mu : V.mem u U)
    (h : Sustains V κ N p T u α.val β.val) : Sustains V κ N q U u α.val β.val := by
  intro l ml
  obtain ⟨f,b,tr,le⟩ := (attain_read ((rs.1 _).mp mu).1).mp (h _ ml)
  obtain ⟨a,ta,ev⟩ := slice_truncation rs tr
  exact (attain_read mu).mpr ⟨a,b,ta,by rw [ev u mu];exact le⟩

theorem sustained_positive (mr : V.mem r T) (ap : 0 < α)
    (h : Sustains V κ N p T r α.val β.val) : InternalTree.Positive V.toSets κ N p T r := by
  have bp := ap.trans_le (sustain_le mr h)
  refine ⟨β.val,β.num,ProductSpace.N.pos.mp bp,?_⟩
  intro l ml
  obtain ⟨f,b,tr,le⟩ := (attain_read mr).mp (h _ ml)
  have gt : number V b ≤ β * number V (V.app f r) :=
    (show number V b ≤ α * number V b by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (ge_one ap)
        (ProductSpace.N.nonneg (number V b))).trans le
  refine ⟨f,b,(β * number V (V.app f r)).val,tr.1,tr.2.1,tr.2.2.1,?_,?_,tr.2.2.2⟩
  · nth_rw 1 [← num_recover (tr.1.2 _ mr).1]
    exact mul_iff.mpr rfl
  rw [ProductSpace.N.sub,num_recover tr.2.1] at gt
  exact gt

theorem high_refinement (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (c : InternalTree.Condition V.toSets κ Φ N p) (L m : Iℕ V) (dp : 0 < δ) :
    ∃ q U s k, InternalTree.Refines V.toSets q p ∧ InternalTree.Condition V.toSets κ Φ N q ∧
      InternalTree.Tree V.toSets κ Φ N q U s ∧ Norms V.toSets U q ∧
      Node V.toSets κ N s k ∧ V.sub L.val k ∧
      Sustains V κ N q U s δ.val (δ+1).val ∧
      ∀ v j n g P, V.mem v U → InternalTree.Cell V.toSets q v j n g P → V.sub m.val n := by
  obtain ⟨T,r,tree,norm,pos⟩ := c
  obtain ⟨a,ma,lo⟩ := norm _ m.num
  let t : Iℕ V := ⟨a,ma⟩
  obtain ⟨s,k,ms,nd,le,h⟩ := high_arbitrarily_deep std sc tree pos dp (L+t)
  obtain ⟨U,q,rs,tq,ref⟩ := slice_tree tree ms
  have nq := slice_norms rs norm
  have hq := slice_sustains rs tq.2.1 (α:=δ) (β:=δ+1) h
  have lk := join_sub (V:=V) (ProductSpace.N.sub.mp (le_add_of_nonneg_right
    (a:=L) (ProductSpace.N.nonneg t))) le
  have ak := join_sub (V:=V) (ProductSpace.N.sub.mp (le_add_of_nonneg_left
    (a:=t) (ProductSpace.N.nonneg L))) le
  refine ⟨q,U,s,k,ref,⟨U,s,tq,nq,sustained_positive tq.2.1 dp hq⟩,tq,nq,nd,lk,hq,?_⟩
  intro v j n g P mv cv
  have nv := (cell_data tq mv cv).1
  have sv := ((rs.1 _).mp mv).2
  have kj : V.sub k j := fun _ mi =>
    (pair_domain (node_map sc nv) (sv _ ((node_map sc nd).2 _ mi).2)).1
  exact lo _ _ _ _ _ ((rs.1 _).mp mv).1 ((slice_cell rs mv).mp cv) (join_sub (V:=V) ak kj)

end
end IU11121.Spectra.FreshRows
