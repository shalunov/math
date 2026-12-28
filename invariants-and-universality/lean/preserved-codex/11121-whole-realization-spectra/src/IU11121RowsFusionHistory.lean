import IU11121RowsFusionCode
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

def FusionRun (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N P r F f : V.obj) :=
  (∃ Y, V.Map f V.omega Y) ∧ ∀ n : Iℕ V,
    (∃ T, FusionState V κ Φ N P (V.app F n.val) (V.app f n.val) T r n) ∧
    ∀ j, V.mem j n.val → Guarded V (V.app f n.val) (V.app f j) j

theorem fusion_history (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cond : InternalTree.Condition V.toSets κ Φ N P) (mf : V.Map F V.omega X)
    (dense : ∀ i, V.mem i V.omega → DenseUnder V κ Φ N P (V.app F i)) :
    ∃ r f, FusionRun V κ Φ N P r F f := by
  obtain ⟨p,T,r,first⟩ := start_fusion std sc cond (dense _ (0:Iℕ V).num)
  let e := fusionContext V Φ N P r F
  have step (n : Iℕ V) (f) (hist : History V (FusionRule V κ) e n.val f) :
      ∃ y, FusionRule V κ e n.val f y := by
    obtain ⟨_,mg⟩ := hist.1
    rcases eq_or_lt_of_le (ProductSpace.N.nonneg n) with z|pos
    · subst n
      exact ⟨p,(fusion_rule_read mf).mpr ⟨⟨T,first⟩,fun _ _ h =>
        (V.laws.empty_spec _ (pair_domain mg h).1).elim⟩⟩
    obtain ⟨a,na⟩ := internal_gap (ge_one pos)
    rw [add_comm] at na
    subst n
    have ma : V.mem a.val (a+1).val := ProductSpace.N.lt.mp (plus_incr a ProductSpace.N.one_pos)
    obtain ⟨g,pg⟩ := prefix_exists V f a.val
    obtain ⟨⟨U,old⟩,prior⟩ := (fusion_rule_read (n:=a) mf).mp (hist.step ma pg)
    obtain ⟨q,S,state,guard⟩ := renew_fusion std sc old (dense _ (a+1).num)
    refine ⟨q,(fusion_rule_read mf).mpr ⟨⟨S,state⟩,?_⟩⟩
    intro j w fj
    have mj := (pair_domain mg fj).1
    rw [next_val] at mj
    rcases (V.mem_succ _ _).mp mj with ja|rfl
    · exact guarded_trans guard (prior _ _ ((prefix_at pg).mpr ⟨fj,ja⟩))
        ((ord_mem V.omega_ord a.num).1 _ ja)
    rw [← map_at mg fj]
    exact guard
  obtain ⟨f,hist⟩ := dependent_history (σ:=e) (fusion_rule_code std κ) V.omega_ord
    (fun i mi => step ⟨i,mi⟩)
  refine ⟨r,f,hist.1,?_⟩
  obtain ⟨_,mg⟩ := hist.1
  intro n
  obtain ⟨g,pg⟩ := prefix_exists V f n.val
  obtain ⟨stage,h⟩ := (fusion_rule_read (n:=n) mf).mp (hist.step n.num pg)
  exact ⟨stage,fun j mj => h _ _ ((prefix_at pg).mpr
    ⟨(mg.2 _ (V.omega_ord.1 _ n.num _ mj)).2,mj⟩)⟩

theorem fusion_sample (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (run : FusionRun V κ Φ N P r F f) :
    ∃ q U, InternalTree.Tree V.toSets κ Φ N q U r ∧
      ∀ L : Iℕ V, ∃ n : Iℕ V, L ≤ n ∧ MatchBelow V κ N (V.app f n.val) q L.val := by
  obtain ⟨Y,mf⟩ := run.1
  obtain ⟨R,rr⟩ := V.relate V.omega Y (V.env f) (fun z => V.atPair (z 2) (z 0) (z 1))
    (by sets16410)
  obtain ⟨q,sh,all⟩ := label_cluster std sc (κ:=κ) rr
    (fun _ m => ⟨_,mf.2 _ m⟩) (by
      intro j p mj _ h
      change V.atPair f j p at h
      rw [← map_at mf h]
      obtain ⟨T,tr,_⟩ := (run.2 ⟨j,mj⟩).1
      exact tree_shaped tr)
  have sample (L : Iℕ V) : ∃ n : Iℕ V, L ≤ n ∧ MatchBelow V κ N (V.app f n.val) q L.val := by
    obtain ⟨j,p,mj,lj,_,eq,h⟩ := all L
    refine ⟨⟨j,mj⟩,ProductSpace.N.sub.mpr lj,?_⟩
    change MatchBelow V κ N (V.app f j) q L.val
    change V.atPair f j p at eq
    rw [map_at mf eq]
    exact h
  obtain ⟨U,tr⟩ := limit_tree std sc (r:=r) (q:=q) ⟨sh,by
    intro L
    obtain ⟨n,_,eq⟩ := sample L
    obtain ⟨T,t,_⟩ := (run.2 n).1
    exact ⟨_,_,t,eq⟩⟩
  exact ⟨q,U,tr,sample⟩

end
end IU11121.Spectra.FreshRows
