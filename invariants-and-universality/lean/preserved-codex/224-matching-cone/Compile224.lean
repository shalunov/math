import ReadOps224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {x y W r₀ : Real M} {o g h p q : Fn M} {j : M.obj} {m n w i : N M}
variable {F P : M.obj} {l k : N M}

def Compiled (y : Real M) (P : M.obj) (n i : N M) :=
  ∃ g, Computes (bit y) g ∧ ∀ (r : Real M) (F : M.obj),
    Execution (bit (join y r)) n P F → Sim r g (reg M F i)

theorem compiledD (y : Real M) (P : M.obj) (n : N M) {t : Γ → N M}
    (h : Num A t) : D A (fun x => Compiled y P n (t x)) := by
  have d : D A (fun x => ∃ G : M.obj, Computes (bit y) (val M G) ∧
      ∀ (r : Real M) (F : M.obj), Execution (bit (join y r)) n P F →
        Sim r (val M G) (reg M F (t x))) := by
    apply D.ex
    apply D.and (D.comp (FnV.fixed (bitIn _)) (FnV.rd (V.last _)))
    apply D.allR
    apply D.all
    apply D.imp (definable_execution ((RV.const y).join (RV.view (V.last A.up)).up).bit
      (Num.const _) (V.const _) (V.last _))
    apply D.allN
    apply tracksD (RV.view (V.last A.up)).up.up (FnV.rd (V.last A).up.up.up)
      (Num.norm (V.last _))
    unfold reg IU823FO.Machine.entry
    fo
  apply d.congr
  intro x
  constructor
  · exact fun ⟨_,c⟩ => ⟨_,c⟩
  rintro ⟨g,c,s⟩
  obtain ⟨G,rfl⟩ := c.1.repr
  exact ⟨G,c,s⟩

theorem compile_step (e₀ : Execution (bit (join y r₀)) n P F)
    (hi : i < n) (prev : ∀ j, j < i → Compiled y P n j) :
    Compiled y P n i := by
  have act (r : Real M) (G) (h : Execution (bit (join y r)) n P G) :
      Row (bit (join y r)) G i (val M P i) (reg M G i) := (h i hi).2
  rcases (e₀ i hi).2 with ⟨u,_⟩|⟨u,_⟩|⟨a,u,_⟩|
    ⟨j,hj,⟨u,_⟩|⟨u,_⟩|⟨u,_⟩|⟨u,_⟩⟩|
    ⟨j,k,hj,hk,⟨u,_⟩|⟨u,_⟩|⟨u,_⟩⟩|⟨j,k,l,hj,hk,hl,u,_⟩
  all_goals rw [u] at act
  · refine ⟨_,probe_comp y,fun r G h => ?_⟩
    rw [op_oracle (act r G h)]
    exact probe_sim r y
  · refine ⟨_,Computes.ident.right.succ,fun r G h => ?_⟩
    rw [op_ident (act r G h)]
    exact tag_sim r (fun i => i)
  · refine ⟨_,Computes.kon (S a),fun r G h => ?_⟩
    rw [op_kon (act r G h)]
    exact tag_sim r (fun _ => a)
  · obtain ⟨g,c,a⟩ := prev _ hj
    refine ⟨_,feedC Computes.ident.right.succ.succ c,fun r G h => ?_⟩
    rw [op_succ (act r G h)]
    exact feed_sim (tag_sim r S) (a r G h)
  · obtain ⟨g,c,a⟩ := prev _ hj
    refine ⟨_,feedC Computes.ident.right.left.succ c,fun r G h => ?_⟩
    rw [op_left (act r G h)]
    exact feed_sim (tag_sim r lo) (a r G h)
  · obtain ⟨g,c,a⟩ := prev _ hj
    refine ⟨_,feedC Computes.ident.right.right.succ c,fun r G h => ?_⟩
    rw [op_right (act r G h)]
    exact feed_sim (tag_sim r IU823FO.hi) (a r G h)
  · obtain ⟨g,c,a⟩ := prev _ hj
    exact ⟨_,seekC c,fun r G h => seek_sim c.1 (a r G h) _ (op_mu (act r G h))⟩
  · obtain ⟨g,c,a⟩ := prev _ hj
    obtain ⟨p,d,b⟩ := prev _ hk
    refine ⟨_,feedC c d,fun r G h => ?_⟩
    rw [op_comp (act r G h)]
    exact feed_sim (a r G h) (b r G h)
  · obtain ⟨g,c,a⟩ := prev _ hj
    obtain ⟨p,d,b⟩ := prev _ hk
    refine ⟨_,bothC c d,fun r G h => ?_⟩
    rw [op_pair (act r G h)]
    exact both_sim (a r G h) (b r G h)
  · obtain ⟨g,c,a⟩ := prev _ hj
    obtain ⟨p,d,b⟩ := prev _ hk
    refine ⟨_,recurC c d,fun r G h => ?_⟩
    rw [op_prim (act r G h)]
    exact prim_sim (a r G h) (b r G h) c.1 d.1 (fnVal _ _) (fnVal _ _)
  · obtain ⟨g,c,a⟩ := prev _ hj
    obtain ⟨p,d,b⟩ := prev _ hk
    obtain ⟨q,e,t⟩ := prev _ hl
    refine ⟨_,branchC c d e,fun r G h => ?_⟩
    rw [op_ifz (act r G h)]
    exact branch_sim (a r G h) (b r G h) (t r G h)

theorem compile_all (h : Execution (bit (join y r₀)) n P F) (hi : i < n) :
    Compiled y P n i := by
  apply byContradiction
  intro bad
  obtain ⟨j,⟨hj,v⟩,l⟩ := least (P:=fun j => j < n ∧ ¬ Compiled y P n j)
    (((Num.norm (V.root M)).lt (Num.const n)).and
      (compiledD y P n (Num.norm (V.root M))).neg) ⟨i,hi,bad⟩
  exact v (compile_step h hj fun k hk => byContradiction fun e => l k hk ⟨trans hk hj,e⟩)

end Joined224
