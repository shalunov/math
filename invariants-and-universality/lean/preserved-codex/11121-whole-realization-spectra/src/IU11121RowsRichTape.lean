import IU11121RowsTapeCylinder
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

theorem cylinder_refinement (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (norm : MinNorm V p T (1:Iℕ V).val)
    {k : Iℕ V} (nd : Node V.toSets κ N r k.val) (big : 2 ≤ k)
    (sq : V.Product V.omega V.omega J) (law : Data V J Z b c g μ)
    (ma : V.mem A b) (md : V.mem D b) (more : MoreInside V μ A D)
    (fin : FiniteSubset V.toSets I J) (early : BelowCut V I k.val)
    (mh : V.Map h I V.two) (cy : Cylinder V.toSets Z I h D)
    (live : ∀ x, V.mem x D → V.mem x A → LiveTape V κ N p T x)
    (safe : ∀ x, V.mem x D → V.mem x A → ∀ s, V.mem s T → MatchesTape V p T s x → ¬V.mem s B) :
    ∃ q U, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ Disjoint V.toSets U B := by
  have large : 2*2 ≤ internalExp 2 k := by
    apply le_trans _ (binary_mono big)
    rw [show (2:Iℕ V) = 0+1+1 by ring,exp_next,exp_next,exp_zero]
    exact le_of_eq (by ring)
  apply tape_refinement std sc tree nn norm nd large
  intro l _
  obtain ⟨K,fk,ik,cov⟩ := tape_cut sc sq κ l fin
  obtain ⟨Y,sp⟩ := V.map_space K V.two
  obtain ⟨S,cap⟩ := intersection V.laws D A
  obtain ⟨X,tx⟩ := tabulate V K D
  obtain ⟨E,te⟩ := tabulate V K S
  have xe : V.sub E X := by
    intro u m
    obtain ⟨v,w,h,t⟩ := (te _).mp m
    exact (tx _).mpr ⟨v,w,((cap _).mp h).1,t⟩
  have loc := table_local sp ik early mh cy law.alg.1 fk.1 tx
  have hit := tape_success (ord_mem V.omega_ord l.num) law.alg.1 cov te
    (law.sub (law.cap md ma cap)) (fun _ m => live _ ((cap _).mp m).1 ((cap _).mp m).2)
    (fun _ m => safe _ ((cap _).mp m).1 ((cap _).mp m).2)
  have half := half_table law ma fk md
    (mono_controls (raw_controls law.alg.1 fin.1 cy) ik) more cap tx te
  obtain ⟨w,mw,_⟩ := more_witness law more
  obtain ⟨v,vm,vw⟩ := restricted ((law.alg.1 _).mp (law.sub md _ mw)) fk.1
  have pos := (number_pos (table_small fk.2 tx)).mpr ⟨_,(tx _).mpr ⟨vm,w,mw,vw⟩⟩
  exact ⟨K,Y,X,E,sp,fk.2,cov,xe,fun _ m => (sp _).mpr ((tx _).mp m).1,loc,hit,pos,half⟩

theorem shared_tape (sp : Space V J Z) (ij : V.sub I J)
    (cy : Cylinder V.toSets Z I h D) (cut : TapeCut V κ N I k)
    (nd : Node V.toSets κ N s k) (mx : V.mem x D) (mw : V.mem w D)
    (hit : MatchesTape V p T s x) : MatchesTape V p T s w := by
  obtain ⟨zx,ex⟩ := (cy _).mp mx
  obtain ⟨zw,ew⟩ := (cy _).mp mw
  obtain ⟨a,ma,ax⟩ := restricted ((sp _).mp zx) ij
  have aw := (graph_sub ma ((sp _).mp zw) ij).mpr (fun u m =>
    (ew u m).trans ((ex u m).symm.trans ((graph_sub ma ((sp _).mp zx) ij).mp ax u m)))
  exact (hit.restricted nd cut (fun _ m => m) ma ((sp _).mp zx) ax).larger aw

end
end IU11121.Spectra.FreshRows
