import SharpActualRankDecodedReads
import SharpActualRankTarskiTable
import SharpActualMarkedBase

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}} {κ H : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v
local notation "D" => M.app H κ

private theorem sharpRankPairFields (p : (V).obj) {a b : M.obj}
    (e : p.val = M.ordered a b) : M.mem a D ∧ M.mem b D :=
  sharp_actual_rank_ordered_components h v (e ▸ p.property)

private theorem sharpRankSameAssignmentEdge (B F A : (V).obj)
    (r : (V).Rel A A B (fun p q => ∃ c c' e,
      p = (V).ordered c e ∧ q = (V).ordered c' e ∧ (V).atPair F c c')) :
    M.Rel A.val A.val B.val (fun p q => ∃ c c' e,
      p = M.ordered c e ∧ q = M.ordered c' e ∧ M.atPair F.val c c') := by
  apply sharp_actual_rank_relation h v A A B ?_ r
  intro p q _ _
  constructor
  · rintro ⟨c,c',e,pf,qf,ed⟩
    exact ⟨c.val,c'.val,e.val,congrArg Subtype.val pf,congrArg Subtype.val qf,ed⟩
  · rintro ⟨c,c',e,pf,qf,ed⟩
    obtain ⟨cD,eD⟩ := sharpRankPairFields h v p pf
    let c₀ : (V).obj := ⟨c,cD⟩
    let c₁ : (V).obj := ⟨c',(sharpRankPairFields h v q qf).1⟩
    let e₀ : (V).obj := ⟨e,eD⟩
    exact ⟨c₀,c₁,e₀,Subtype.ext pf,Subtype.ext qf,ed⟩

/-- Transport the original internally coded DecodedDef witness in full:
same assignment stock, same ranked formula nodes, same atomic and
binder graphs, same Tarski solution and same output subsets. -/
theorem sharp_actual_rank_decoded_def
    (U C EL ER ML MR A Par L R B W : (V).obj)
    (defin : sharpDecodedDef V U C EL ER ML MR A Par L R B W) :
    sharpDecodedDef M U.val C.val EL.val ER.val ML.val MR.val A.val Par.val
      L.val R.val B.val W.val := by
  obtain ⟨E,P,K,At,Lf,Rf,Q,Hf,En,S,T,env,node,rank,child,atoms,quant,left,right,body,
    entry,table,exists_entry,cols,ws⟩ := defin
  let get (O : (V).obj) (x : M.obj) (hO : M.mem x O.val) : (V).obj :=
    ⟨x,sharp_actual_rank_member h v O hO⟩
  refine ⟨E.val,P.val,K.val,At.val,Lf.val,Rf.val,Q.val,Hf.val,En.val,S.val,T.val,
    sharp_actual_rank_map_space_read h v (V).omega U E env,
    (sharp_actual_rank_product h v C E P).mp node,
    (RankSets.map_iff h v K P (V).omega).mp rank,
    sharp_actual_rank_decoded_children h v P K Lf Rf Hf rank child,?_,?_,
    sharpRankSameAssignmentEdge h v Lf L P left,sharpRankSameAssignmentEdge h v Rf R P right,
    ?_,?_,sharp_actual_rank_tarski_table h v P At Lf Rf Q Hf S table,?_,?_,?_⟩
  · intro p
    constructor
    · intro pa
      obtain ⟨pP,c,g,eq,val⟩ := (atoms (get At p pa)).mp pa
      exact ⟨pP,c.val,g.val,congrArg Subtype.val eq,
        (sharp_actual_rank_decoded_atoms h v EL ER ML MR A Par c g).mp val⟩
    · rintro ⟨pP,c,g,eq,val⟩
      let p' := get P p pP
      obtain ⟨cD,gD⟩ := sharpRankPairFields h v p' eq
      let c' : (V).obj := ⟨c,cD⟩
      let g' : (V).obj := ⟨g,gD⟩
      exact (atoms p').mpr ⟨pP,c',g',Subtype.ext eq,
        (sharp_actual_rank_decoded_atoms h v EL ER ML MR A Par c' g').mpr val⟩
  · intro p
    constructor
    · intro pq
      obtain ⟨pP,c,g,b,ep,ed⟩ := (quant (get Q p pq)).mp pq
      exact ⟨pP,c.val,g.val,b.val,congrArg Subtype.val ep,ed⟩
    · rintro ⟨pP,c,g,b,ep,ed⟩
      let p' := get P p pP
      obtain ⟨cD,gD⟩ := sharpRankPairFields h v p' ep
      let c' : (V).obj := ⟨c,cD⟩
      let g' : (V).obj := ⟨g,gD⟩
      let b' : (V).obj := ⟨b,RankSets.pair_range_in h v B ed⟩
      exact (quant p').mpr ⟨pP,c',g',b',Subtype.ext ep,ed⟩
  · intro p q pP qP
    let p' := get P p pP
    let q' := get P q qP
    constructor
    · intro em
      obtain ⟨c,b,g,f,x,ep,eq,ed,xU,push⟩ := (body p' q' pP qP).mp em
      exact ⟨c.val,b.val,g.val,f.val,x.val,congrArg Subtype.val ep,congrArg Subtype.val eq,
        ed,xU,(sharp_actual_rank_assignment_push h v g f x).mp push⟩
    · rintro ⟨c,b,g,f,x,ep,eq,ed,xU,push⟩
      obtain ⟨cD,gD⟩ := sharpRankPairFields h v p' ep
      obtain ⟨bD,fD⟩ := sharpRankPairFields h v q' eq
      let c' : (V).obj := ⟨c,cD⟩
      let b' : (V).obj := ⟨b,bD⟩
      let g' : (V).obj := ⟨g,gD⟩
      let f' : (V).obj := ⟨f,fD⟩
      let x' := get U x xU
      exact (body p' q' pP qP).mpr ⟨c',b',g',f',x',Subtype.ext ep,Subtype.ext eq,ed,xU,
        (sharp_actual_rank_assignment_push h v g' f' x').mpr push⟩
  · intro i x d ip xu dp
    let i' := get P i ip
    let x' := get U x xu
    let d' := get P d dp
    constructor
    · intro eid
      obtain ⟨c,g,f,ei,ed,push⟩ := (entry i' x' d' ip xu dp).mp eid
      exact ⟨c.val,g.val,f.val,congrArg Subtype.val ei,congrArg Subtype.val ed,
        (sharp_actual_rank_assignment_push h v g f x').mp push⟩
    · rintro ⟨c,g,f,ei,ed,push⟩
      obtain ⟨cD,gD⟩ := sharpRankPairFields h v i' ei
      let c' : (V).obj := ⟨c,cD⟩
      let g' : (V).obj := ⟨g,gD⟩
      let f' : (V).obj := ⟨f,(sharpRankPairFields h v d' ed).2⟩
      exact (entry i' x' d' ip xu dp).mpr ⟨c',g',f',Subtype.ext ei,Subtype.ext ed,
        (sharp_actual_rank_assignment_push h v g' f' x').mpr push⟩
  · intro i x ip xu
    obtain ⟨d,dp,ed,uniq⟩ := exists_entry (get P i ip) (get U x xu) ip xu
    refine ⟨d.val,dp,ed,fun z ze => ?_⟩
    let z' : (V).obj := ⟨z,RankSets.pair_range_in h v En ze⟩
    exact congrArg Subtype.val (uniq z' ze)
  · intro i x ip xu
    exact (cols (get P i ip) (get U x xu) ip xu).trans
      (sharp_actual_rank_column_exists h v En S (get P i ip) (get U x xu))
  · intro B₀
    constructor
    · intro bw
      let b' := get W B₀ bw
      obtain ⟨i,im,read⟩ := (ws b').mp bw
      refine ⟨i.val,im,fun x => ?_⟩
      constructor
      · intro xb
        let x' := get b' x xb
        have ⟨xu,rd⟩ := (read x').mp xb
        exact ⟨xu,(sharp_actual_rank_column_exists h v En S i x').mp rd⟩
      · rintro ⟨xu,rd⟩
        let x' := get U x xu
        exact (read x').mpr ⟨xu,(sharp_actual_rank_column_exists h v En S i x').mpr rd⟩
    · rintro ⟨i,ip,read⟩
      have bp := (M.laws.power_spec U.val B₀).mpr (fun x xb => ((read x).mp xb).1)
      let b' : (V).obj := get ((V).power U) B₀ bp
      let i' := get P i ip
      refine (ws b').mpr ⟨i',ip,fun x => ?_⟩
      exact (read x.val).trans (and_congr Iff.rfl (sharp_actual_rank_column_exists h v En S i' x).symm)

/-- The actual marked Def successor, including the literal empty
base, is exactly the same rank-internal and ambient mathematical
operation on the same old domain and bounded mark. -/
theorem sharp_actual_rank_marked_step (Par U W : (V).obj) :
    sharpMarkedDefBase V Par U W ↔ sharpMarkedDefBase M Par.val U.val W.val := by
  have up {Z : (V).obj} :
      sharpMarkedDefBase V Par U Z → sharpMarkedDefBase M Par.val U.val Z.val := by
    rintro (⟨u,z⟩|⟨u,P,C,EL,ER,ML,MR,A,L,R,B,syn,t⟩)
    · exact .inl ⟨congrArg Subtype.val u,congrArg Subtype.val z⟩
    · exact .inr ⟨fun e => u (Subtype.ext e),P.val,C.val,EL.val,ER.val,ML.val,MR.val,
        A.val,L.val,R.val,B.val,sharp_actual_rank_literal_syntax h v P C EL ER ML MR A L R B syn,
        sharp_actual_rank_decoded_def h v U C EL ER ML MR A Par L R B Z t⟩
  refine ⟨up,fun w => ?_⟩
  obtain ⟨Z,z,_⟩ := sharp_marked_def_base_exists_unique V Par U
  obtain ⟨_K,_,uniq⟩ := sharp_marked_def_base_exists_unique M Par.val U.val
  have e : Z = W := Subtype.ext ((uniq Z.val (up z)).trans (uniq W.val w).symm)
  exact e ▸ z

end IU13B2.Dyadic.InternalTree.Loom
