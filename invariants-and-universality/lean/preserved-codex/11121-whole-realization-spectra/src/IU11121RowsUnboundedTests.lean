import IU11121RowsGraphLabels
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

theorem extend_at (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ms : V.mem s T) (nd : Node V.toSets κ N s k)
    (mh : V.mem h V.omega) (kh : V.sub k h) :
    ∃ w, V.mem w T ∧ Node V.toSets κ N w h ∧ V.sub s w := by
  have ind := V.induct (push s (push T (V.env N)))
    (fun z => ∃ w j, V.mem w (z 2) ∧ Node V.toSets κ (z 3) w j ∧
      V.sub (z 1) w ∧ V.sub (z 0) j)
    (by solveTree11121 std)
  have big : ∃ w j, V.mem w T ∧ Node V.toSets κ N w j ∧ V.sub s w ∧ V.sub h j := by
    refine ind ⟨s,k,ms,nd,fun _ m => m,fun _ m => (V.laws.empty_spec _ m).elim⟩ ?_ _ mh
    rintro i mi ⟨w,j,mw,nw,sw,ij⟩
    obtain ⟨_,_,j',n,g,P,_,nw',cr,ev⟩ := tree.2.2 _ mw
    obtain rfl := node_level nw nw'
    obtain ⟨v,mv⟩ := inhabited_of_ne cr.2.2.2.1
    obtain ⟨u,ch,_⟩ := (ev _).mp mv
    refine ⟨u,V.succ j,ch.1,ch.2.1,fun _ m => ch.2.2 _ (sw _ m),?_⟩
    let a : Iℕ V := ⟨i,mi⟩
    let b : Iℕ V := ⟨j,nw.1⟩
    have le : a+1 ≤ b+1 := add_le_add_left (show a ≤ b from ij) _
    rw [ProductSpace.N.sub,next_val,next_val] at le
    exact le
  obtain ⟨w,j,mw,nw,sw,hj⟩ := big
  obtain ⟨u,nu,uw⟩ := node_truncate sc nw mh hj
  have su := node_compare sc nd nu nw sw uw kh
  exact ⟨u,(tree.2.2 _ mw).2.1 _ _ nu (fun _ m => su _ ((tree.2.2 _ ms).1 _ m)) uw,nu,su⟩

theorem capture_from_deep (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (obs : ∀ l, V.mem l V.omega → ∃ C h, V.mem h V.omega ∧ V.sub l h ∧
      AllCuts V κ Φ N p r C ∧
      ∀ s k w, V.mem s T → Node V.toSets κ N s k → V.mem k l → V.mem s B →
        V.mem w T → Node V.toSets κ N w h → V.sub s w → V.mem w C) :
    ∃ q U, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ Disjoint V.toSets U B := by
  apply all_cuts_refine std sc tree nn
  intro l ml
  obtain ⟨C,h,mh,lh,cuts,link⟩ := obs _ ml
  let a : Iℕ V := ⟨h,mh⟩
  obtain ⟨q,U,tr,ref,near,att,avoid⟩ := cuts _ (a+1).num
  have ha : a < a+1 := lt_add_of_pos_right _ ProductSpace.N.one_pos
  refine ⟨q,U,tr,ref,near,attain_mono att (fun _ m => ProductSpace.N.sub.mp ha.le _ (lh _ m)),?_⟩
  intro s k ms ns mk bad
  let b : Iℕ V := ⟨k,ns.1⟩
  have lt : b < a := ProductSpace.N.lt.mpr (lh _ mk)
  obtain ⟨w,mw,nw,sw⟩ := extend_at std sc tr ms ns mh (ProductSpace.N.sub.mp lt.le)
  exact avoid w h mw nw (ProductSpace.N.lt.mp ha)
    (link _ _ _ (refined_domain tree tr ref _ ms) ns mk bad (refined_domain tree tr ref _ mw) nw sw)

end
end IU11121.Spectra.FreshRows
