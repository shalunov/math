import IU4102PreparedClean
import IU4102JointChain

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}

def CoversDigits (P : RawPlan M) (N₀ : M.obj) (d w : N M) : Prop :=
  ∀ i, ∀ l m : N M, l < d → IU4102.rel N₀ i m.v l.v → Cover w (cp (rankIndex P i) m)

theorem coversCode (P : RawPlan M) (N₀ : M.obj) {d w : Γ → N M} (dd : Num A d) (dw : Num A w) :
    D A (fun t => CoversDigits P N₀ (d t) (w t)) := by
  unfold CoversDigits
  apply D.all
  apply D.allN
  apply D.allN
  let i := (V.last A).up.up
  let l := (Num.norm (V.last A.up)).up
  let m := Num.norm (V.last A.up.up)
  exact (l.lt dd.up.up.up).imp ((rel_code' (V.const N₀) i m.v l.v).imp
    (cover_code dw.up.up.up ((rank_index_code P i).cp m)))

variable (s : Setting M)

theorem coverDigits (b : Batch M) (num : PairNumbering M.omega I z o)
    (bank : ColumnBank M.omega s.P.a I z o e N₀)
    (act : TreeAction M.omega s.P.a s.L s.W U) (d : N M) :
    ∃ w, ClosedShape s.P s.L s.W w ∧ Completes s.P.a s.P.I U w ∧ CoversDigits s.P N₀ d w := by
  let good (j : N M) := ∃ w, ClosedShape s.P s.L s.W w ∧ Completes s.P.a s.P.I U w ∧
    CoversDigits s.P N₀ j w
  have code : D (base M) (fun t => good (asN M t)) := by
    apply D.exN
    let w := Num.norm (V.last (base M))
    exact (closed_shape_code s.P s.L s.W w).and
      ((completes_code (V.const _) (V.const _) (V.const U) w).and
        (coversCode s.P N₀ (Num.norm (V.root M)).up w))
  have beg : good 0 := by
    refine ⟨_,initial_closed (contextOf s b),?_,fun _ l _ lz => (lt0 _ lz).elim⟩
    rintro _ _ ⟨i,ih,_⟩
    simp only [initial,IU4101Fusion.frame,lo_cp,lo_tab] at ih
    exact (lt0 i ih).elim
  apply D.ind (r:=good) code beg _ d
  rintro j ⟨w,sh,com,old⟩
  by_cases hit : ∃ i, ∃ m : N M, IU4102.rel N₀ i m.v j.v
  · obtain ⟨i,m,im⟩ := hit
    have ar : active s.P (lo (cp (rankIndex s.P i) m)) := by
      rw [lo_cp]
      exact (rank_index_actual (P:=s.P) (bank.typeOf im).1).2
    obtain ⟨v,a,_,ok,done,p⟩ := cover_source s act sh com ar
    obtain ⟨t,b,_,fine,all,q⟩ := cover_target s act ok done ar
    refine ⟨t,fine,all,?_⟩
    intro k l n lj kn
    rcases ltS.mp lj with rfl|h
    · obtain ⟨rfl,eq⟩ := bank.distinct num im kn
      cases N.ext eq
      obtain ⟨r,mr⟩ := p
      exact ⟨⟨r,meets_mono b mr⟩,q⟩
    obtain ⟨⟨r,nr⟩,⟨u,un⟩⟩ := old k l n h kn
    exact ⟨⟨r,meets_mono b (meets_mono a nr)⟩,⟨u,meets_mono b (meets_mono a un)⟩⟩
  refine ⟨w,sh,com,?_⟩
  intro i l m lj im
  exact old i l m ((ltS.mp lj).resolve_left fun eq => hit ⟨i,m,eq ▸ im⟩) im

theorem keepDigits {T : M.obj} (act : TreeAction M.omega s.P.a s.L s.W U)
    (sh : ClosedShape s.P s.L s.W w) (com : Completes s.P.a s.P.I U w)
    (cover : CoversDigits s.P N₀ d w) (new' : Completes s.P.a s.P.I T w) :
    KeepsDigits N₀ d.v U T := by
  intro i m n l mn ld pos
  obtain ⟨ia,mw,nw⟩ := act.types mn
  obtain ⟨eq,ar⟩ := rank_index_actual (P:=s.P) ia
  let b : N M := ⟨l,(IU4103.omegaOrd s.P.H s.P.hw).1 d.v d.ok l ld⟩
  rcases pos with ml|nl
  · obtain ⟨q,mq⟩ := (cover i b ⟨m,mw⟩ ld ml).1
    have pin : IU4102.val s.P.I i (lo (cp (rankIndex s.P i) (⟨m,mw⟩ : N M))).v := by
      rw [lo_cp]
      have ar' := ar
      unfold active at ar'
      rwa [eq] at ar'
    have old := com _ _ mq i ia pin
    have step := new' _ _ mq i ia pin
    rw [hi_cp] at old step
    exact act.single old mn ▸ step
  obtain ⟨_,_,pin⟩ := pinned_at sh ar (cover i b ⟨n,nw⟩ ld nl).2
  rw [eq] at pin
  exact act.distinct (pin.moved com) mn ▸ pin.moved new'

#print axioms coversCode
#print axioms coverDigits
#print axioms keepDigits
end IU4102Physical
