import IU11121RowsLevelBudget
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

theorem level_weights (std : StandardApp V) {a b e : Iℕ V}
    (mf : V.Map f T V.omega)
    (lvl : LevelBudget V κ Φ N p T B R l m f a.val b.val e.val k) :
    ∃ u v, V.Map u T V.omega ∧ V.Map v T V.omega ∧
      (∀ x, V.mem x T → V.sub (V.app u x) b.val) ∧
      (∀ x, V.mem x T → V.sub (V.app v x) b.val) ∧
      ∀ x, V.mem x T → Node V.toSets κ N x k →
        BranchSuccess V κ Φ N p B R l m x (V.app u x) b.val false ∧
        BranchSuccess V κ Φ N p B R l m x (V.app v x) b.val true ∧
        number V (V.app f x) * a ≤ number V (V.app u x) + number V (V.app v x) + e := by
  obtain ⟨C,pr⟩ := V.cartesian V.omega V.omega
  obtain ⟨r,rr⟩ := V.relate T C
    (push Φ (push N (push p (push B (push R (push l (push m (push a.val (push b.val
      (push e.val (push f (V.env k))))))))))))
    (fun z => ∃ x y, z 1 = V.ordered x y ∧ V.sub x (z 10) ∧ V.sub y (z 10) ∧
      (Node V.toSets κ (z 3) (z 0) (z 13) → ∃ w, V.atPair (z 12) (z 0) w ∧
        Shares V κ (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 0) (z 9) (z 10) (z 11) w x y))
    (by repeat' first | apply dShares std | apply codeNode std | apply D.orderedEq | apply D.atPair | apply D.sub | apply D.some | apply D.both | apply D.imp)
  obtain ⟨q,mq,ev⟩ := select rr (by
    intro s ms
    by_cases nd : Node V.toSets κ N s k
    · obtain ⟨w,x,y,atw,sh⟩ := lvl _ ms nd
      exact ⟨_,(pr _).mpr ⟨_,_,sh.1,sh.2.1,rfl⟩,x,y,rfl,sh.2.2.1,sh.2.2.2.1,fun _ => ⟨w,atw,sh⟩⟩
    have sub : V.sub V.empty b.val := fun _ h => (V.laws.empty_spec _ h).elim
    exact ⟨_,(pr _).mpr ⟨_,_,V.laws.infinity.1.1,V.laws.infinity.1.1,rfl⟩,_,_,rfl,sub,sub,
      fun h => (nd h).elim⟩)
  obtain ⟨u,v,mu,mv,eq⟩ := pair_components pr mq
  have out (x) (mx : V.mem x T) : V.sub (V.app u x) b.val ∧ V.sub (V.app v x) b.val ∧
      (Node V.toSets κ N x k → Shares V κ Φ N p B R l m x a.val b.val e.val (V.app f x)
        (V.app u x) (V.app v x)) := by
    obtain ⟨i,j,ex,ib,jb,h⟩ := ev _ mx
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) ((eq _ mx).symm.trans ex)
    refine ⟨ib,jb,?_⟩
    intro nd
    obtain ⟨w,mw,sh⟩ := h nd
    rw [map_at mf (show V.atPair f x w from mw)]
    exact sh
  refine ⟨u,v,mu,mv,fun _ m => (out _ m).1,fun _ m => (out _ m).2.1,?_⟩
  intro x mx nd
  have sh := (out _ mx).2.2 nd
  rw [← num_recover (mf.2 _ mx).1,← num_recover (mu.2 _ mx).1,← num_recover (mv.2 _ mx).1,shares_iff] at sh
  refine ⟨?_,?_,sh.2.2.2.2⟩
  · have h := sh.2.2.1
    rw [num_recover (mu.2 _ mx).1] at h
    exact h
  have h := sh.2.2.2.1
  rw [num_recover (mv.2 _ mx).1] at h
  exact h

end
end IU11121.Spectra.FreshRows
