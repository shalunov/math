import IU4102PreparedSplitPair

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native IU4101InternalEnumeration
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M) {D₀ d t v : M.obj}

open IU4102 IU4103 IU4103.Form in
theorem fibre_tables (i U : M.obj) :
    ∃ G F, (∀ k, M.mem k M.omega → ∀ l, M.mem l (read M G k) ↔
        M.mem l U ∧ Siblings M.omega s.P.a s.L s.W i k l) ∧
      ∀ k, M.mem k M.omega → M.mem (read M F k) M.omega ∧
        FreeSlot s.P.a s.L s.W i k (read M F k) := by
  let P := fun k T : M.obj => ∀ l, M.mem l T ↔
    M.mem l U ∧ Siblings M.omega s.P.a s.L s.W i k l
  obtain ⟨G,gG,rd⟩ := codedGraph (A:=el M.omega) (T:=fun _ => True) s.P.H
    ⟨M.omega,fun _ => Iff.rfl⟩ P
    (.all (iffF (.mem 0 1) (both (.mem 0 3) (siblingsF 4 5 6 7 8 2 0))))
    (IU4102.push U (IU4102.push M.omega (IU4102.push s.P.a (IU4102.push s.L (IU4102.push s.W (fun _ => i))))))
    (by intros; simp only [P,sat,iffS,andS,siblingsS,IU4102.push]; rfl)
    (by
      intro k _
      obtain ⟨Y,hy⟩ := IU4103.sep s.P.H U (Siblings M.omega s.P.a s.L s.W i k)
        (siblingsF 1 2 3 4 5 6 0) (IU4102.push M.omega (IU4102.push s.P.a
          (IU4102.push s.L (IU4102.push s.W (IU4102.push i (fun _ => k)))))) (by intro; simp only [siblingsS,IU4102.push])
      exact ⟨Y,trivial,fun Z => ⟨fun p => M.ext _ _ fun l => (p l).trans (hy l).symm,
        fun e => e.symm ▸ (show P k Y from hy)⟩⟩)
  obtain ⟨F,gF,dig⟩ := codedGraph (A:=el M.omega) (T:=el M.omega) s.P.H
    ⟨M.omega,fun _ => Iff.rfl⟩ (FreeSlot s.P.a s.L s.W i) (freeSlotF 2 3 4 5 1 0)
    (IU4102.push s.P.a (IU4102.push s.L (IU4102.push s.W (fun _ => i)))) (by intros; simp only [freeSlotS,IU4102.push])
    (by
      intro k kw
      obtain ⟨n,nw,kn⟩ := s.trees.digit (i:=i) kw
      exact ⟨n,nw,fun m => ⟨fun km => s.trees.digitEq km kn,fun e => e.symm ▸ kn⟩⟩)
  exact ⟨G,F,fun _ kw => ((rd _ _).mp (legal_read_old gG kw)).2,fun _ kw =>
    ⟨(typed gF (legal_read_old gF kw)).2,((dig _ _).mp (legal_read_old gF kw)).2⟩⟩

/-- The free digit at a slot indexes the increasing enumeration of
the selected subset of its own parent fibre. -/
theorem fibre_indices (i U : M.obj) (sub : M.sub U M.omega)
    (many : ∀ k n : N M, ∃ j : N M, n ≤ j ∧
      Siblings M.omega s.P.a s.L s.W i k.v j.v ∧ M.mem j.v U) :
    ∃ f, IU4103.maps f M.omega M.omega ∧ IU4101.inj f ∧
      (∀ k l, IU4102.val f k l → Siblings M.omega s.P.a s.L s.W i k l) ∧
      ∀ l, (∃ k, IU4102.val f k l) ↔ M.mem l U := by
  obtain ⟨G,F,rd,dig⟩ := fibre_tables s i U
  let T := fun k => read M G k
  let δ := fun k => asN M (read M F k)
  have inf (k : M.obj) (kw : M.mem k M.omega) : Unbounded (T k) := by
    intro n
    obtain ⟨l,bnd,sib,p⟩ := many ⟨k,kw⟩ n
    exact ⟨l,bnd,(rd _ kw _).mpr ⟨p,sib⟩⟩
  have compat {k l : M.obj} (kw : M.mem k M.omega) (lw : M.mem l M.omega)
      (sib : Siblings M.omega s.P.a s.L s.W i k l) : T k = T l := by
    apply M.ext
    intro m
    exact (rd k kw m).trans ((and_congr_right fun _ =>
      ⟨Siblings.trans sib.symm,Siblings.trans sib⟩).trans (rd l lw m).symm)
  obtain ⟨f,gf,readf⟩ := graph_exact M.omega (P:=IU4102.el M.omega)
    (enum_code ((V.const G).rd (V.root M)) (Num.norm ((V.const F).rd (V.root M)))).v
    (fun _ _ => N.ok _)
  have valid (k l : M.obj) (kl : IU4102.val f k l) :
      M.mem l U ∧ Siblings M.omega s.P.a s.L s.W i k l := by
    obtain ⟨kw,rfl⟩ := (readf k l).mp kl
    exact (rd k kw _).mp (enum_mem (inf k kw) (δ k))
  refine ⟨f,gf,?_,fun _ _ kl => (valid _ _ kl).2,fun l => ⟨fun ⟨k,kl⟩ => (valid k l kl).1,?_⟩⟩
  · intro k l m km lm
    obtain ⟨kw,e⟩ := (readf k m).mp km
    obtain ⟨lw,r⟩ := (readf l m).mp lm
    have sib := (valid k m km).2.trans (valid l m lm).2.symm
    have equal : enum (T k) (δ k) = enum (T l) (δ l) := N.ext (e.symm.trans r)
    rw [compat kw lw sib] at equal
    have eq := enum_injective (inf l lw) equal
    obtain ⟨dw,kd⟩ := dig k kw
    obtain ⟨ew,le⟩ := dig l lw
    have d : read M F k = read M F l := by
      let a : N M := ⟨_,dw⟩
      let b : N M := ⟨_,ew⟩
      exact congrArg N.v (((asN_v a).symm.trans eq).trans (asN_v b))
    exact s.trees.fibreUnique s.P.H sib kd (d.symm ▸ le)
  · intro lu
    have lw := sub _ lu
    let a : N M := ⟨l,lw⟩
    obtain ⟨n,eq⟩ := enum_onto (inf l lw) (x:=a) ((rd l lw l).mpr ⟨lu,Siblings.refl⟩)
    obtain ⟨k,kw,sib,kd⟩ := s.trees.fibreOnto (i:=i) s.P.H lw n.ok
    have dn : δ k = n := by
      unfold δ
      rw [s.trees.digitEq (dig k kw).2 kd,asN_v]
    refine ⟨k,(readf k l).mpr ⟨kw,?_⟩⟩
    change l = (enum (T k) (δ k)).v
    rw [compat kw lw sib.symm,dn,eq]

theorem common_indices (act : Actual s h D₀) (e : Earlier s h d t v) :
    ∃ f, IU4103.maps f M.omega M.omega ∧ IU4101.inj f ∧
      (∀ k l, IU4102.val f k l → Siblings M.omega s.P.a s.L s.W v k l) ∧
      ∀ l : N M, (∃ k, IU4102.val f k l.v) ↔ Matched (bookOf s h) d t v l := by
  obtain ⟨U,rd⟩ := IU823FO.sep M.omega (matched_code (bookOf s h) d t v (Num.norm (V.root M)))
  have ev (l : N M) : M.mem l.v U ↔ Matched (bookOf s h) d t v l := by
    rw [rd,asN_v,and_iff_right l.ok]
  obtain ⟨f,gf,inj,par,r⟩ := fibre_indices s v U (fun _ p => ((rd _).mp p).1)
    (fun k n => by
      obtain ⟨l,b,sib,ok⟩ := (fibre_many s h act e k n).1
      exact ⟨l,b,sib,(ev l).mpr ((matched_iff s h e.right e.here e.below l act).mpr ok)⟩)
  exact ⟨f,gf,inj,par,fun l => (r l.v).trans (ev l)⟩

#print axioms fibre_indices
#print axioms common_indices
end IU4102PreparedSplit
