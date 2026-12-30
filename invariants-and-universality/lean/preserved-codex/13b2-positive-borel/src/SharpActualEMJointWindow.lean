import SharpActualEMWindowLift
import SharpActualEMWindowContext
import SharpActualEMSplit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P J : V.obj → Prop}
  {A γ b d r L Y Z i F a : V.obj}

/-- Both blocks have the prescribed internal lengths. The first one
supplies fixed later names. The second one supplies actual receiving
caps. More generally every tail cap above i works. -/
structure SharpEMJointWindow (V : ZFCModel.{0}) (A : V.obj) (P J : V.obj → Prop)
    (b d r L Y Z i F a : V.obj) : Prop where
  large : ¬ V.AtMost Y L
  anchor : J i ∧ P i ∧ V.mem b i
  moving : ∀ x, V.mem x Y → J x ∧ P x ∧ V.mem b x ∧ V.mem x i
  fixedMap : V.Map Z d i
  fixed : ∀ l, V.mem l d → J (V.app Z l) ∧ P (V.app Z l) ∧ ∀ x, V.mem x Y → V.mem x (V.app Z l)
  increasing : ∀ l m, V.mem l d → V.mem m d → V.mem l m → V.mem (V.app Z l) (V.app Z m)
  top : J a
  capMap : V.Map F r a
  caps : ∀ l, V.mem l r → J (V.app F l) ∧ P (V.app F l) ∧ V.mem i (V.app F l)
  ordered : ∀ l m, V.mem l r → V.mem m r → V.mem l m → V.mem (V.app F l) (V.app F m)
  change : ∀ x y, V.mem x Y → V.mem y Y → ∀ j U O C E S, J j → V.mem i j →
    sharpEMCutFrame V A j U O C E S → sharpEMWindowChange V A b x y d Z U C S

/-- Choose the witness after fixing both lengths and the moving family
size. Neither internal length is bounded by the ambient omega. -/
theorem sharp_actual_em_joint_window (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ)
    (ob : V.Ordinal b) (od : V.Ordinal d) (or' : V.Ordinal r) (L : V.obj) :
    ∃ σ D Y Z i F a,
      let w := sharpEMWordWitness V γ σ σ D D
      SharpEMCandidateFacts V A γ w ∧
      SharpEMJointWindow V A (sharpEMWordPoint V A w) J b d r L Y Z i F a := by
  obtain ⟨δ,ot,ctx⟩ := sharp_actual_em_window_context V A b d L
  obtain ⟨N,split⟩ := sharp_actual_em_split ot (sharp_em_succ_ordinal od)
  obtain ⟨κ,ok,large⟩ := sharp_actual_em_hartogs V N
  obtain ⟨M,sep⟩ := sharp_actual_em_split ok or'
  have high := sharp_actual_em_high_blocks (fun _ h => (tail.ord _ h).1) tail.blocks ob
  obtain ⟨σ,D,X,a,W,big,⟨ja,_⟩,facts,pts⟩ := sharp_actual_em_joint_rows og ag
    (fun i h => tail.ord i h.1) (fun _ h => sharp_actual_em_inner_limits tail h.1) high M
  let w := sharpEMWordWitness V γ σ σ D D
  let P := sharpEMWordPoint V A w
  have each (x) (xx : V.mem x X) : J x ∧ P x ∧ V.mem b x ∧ V.mem x a := by
    obtain ⟨⟨jx,bx⟩,xa,_,_,_,_,_,_,_,rows,_⟩ := pts _ xx
    exact ⟨jx,sharp_actual_em_word_rows_iff.mpr ⟨_,_,_,_,_,_,_,_,_,_,rows⟩,bx,xa⟩
  have oa := (tail.ord _ ja).1
  have xa : V.sub X a := fun _ u => (each _ u).2.2.2
  obtain ⟨B,F,sub,kb,fm,inc,order⟩ := sep X a oa xa big
  obtain ⟨T,H,tb,dt,hm,asc,lo⟩ := split B a oa (fun _ h => xa _ (sub _ h))
    (fun bn => large (ZFCModel.trans kb bn))
  let i := V.app H d
  have last : V.mem d (V.succ d) := (V.mem_succ _ _).mpr (.inr rfl)
  have ext : V.sub d (V.succ d) := fun _ h => (V.mem_succ _ _).mpr (.inl h)
  have ib : V.mem i B := (hm.2 _ last).1
  obtain ⟨ji,pi,bi,_⟩ := each _ (sub _ ib)
  obtain ⟨oi,gi⟩ := tail.ord _ ji
  obtain ⟨K,O,C,E,S,frame⟩ := sharp_actual_em_cut_at A oi
  obtain ⟨_,ak,ik,_⟩ := sharp_actual_em_history_mark ag oi gi (sharp_actual_em_order_last frame.1.2)
  obtain ⟨Z,zm,eq⟩ := sharp_restrict_assignment hm ext
  have same (l) (ld : V.mem l d) : V.app Z l = V.app H l :=
    map_at zm ((eq _ _ ld).mp (hm.2 _ (ext _ ld)).2)
  have zi : V.Map Z d i := by
    refine ⟨zm.1,fun l ld => ⟨?_,(zm.2 _ ld).2⟩⟩
    rw [same _ ld]
    exact asc _ _ (ext _ ld) last ld
  have ti : V.sub T i := fun _ h => lo _ _ h last
  obtain ⟨Y,yt,size,chg⟩ := ctx _ _ _ _ _ _ frame ak (ik _ bi) T Z
    (fun _ h => ik _ (ti _ h)) dt ⟨zi.1,fun _ h => ⟨ik _ (zi.2 _ h).1,(zi.2 _ h).2⟩⟩
  refine ⟨σ,D,Y,Z,i,F,a,facts,size,⟨ji,pi,bi⟩,?_,zi,?_,?_,ja,⟨fm.1,fun _ h => ⟨xa _ (fm.2 _ h).1,(fm.2 _ h).2⟩⟩,?_,inc,?_⟩
  · intro x xy
    obtain ⟨jx,px,bx,_⟩ := each _ (sub _ (tb _ (yt _ xy)))
    exact ⟨jx,px,bx,ti _ (yt _ xy)⟩
  · intro l ld
    obtain ⟨jl,pl,_⟩ := each _ (sub _ (zm.2 _ ld).1)
    exact ⟨jl,pl,fun x xy => (same _ ld).symm ▸ lo x l (yt _ xy) (ext _ ld)⟩
  · intro l m ld md lm
    rw [same _ ld,same _ md]
    exact asc _ _ (ext _ ld) (ext _ md) lm
  · intro l lr
    obtain ⟨jl,pl,_⟩ := each _ (fm.2 _ lr).1
    exact ⟨jl,pl,order _ _ ib lr⟩
  intro x y xx yy j U Q D' F' T' jj ij cut
  exact sharp_actual_em_window_lift og ag tail ji jj ij frame cut bi
    (ti _ (yt _ xx)) (ti _ (yt _ yy)) zi (chg _ _ xx yy)

end IU13B2.Dyadic.InternalTree.Loom
