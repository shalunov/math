import SharpActualEMTupleImage
import SharpActualEMCompatibilitySteps
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ : V.obj} {J : V.obj → Prop}

/-- A color is the pair of a literal type and a diagram of all mounted
words. The graph retains the original block addresses from slot two on. -/
private def jointColor (V : ZFCModel.{0}) (F two o A γ a W r d : V.obj) : Prop :=
  ∃ f x σ L g Fixed Key Words Z α Y,
    V.atPair F r f ∧ V.atPair f two x ∧ d = V.ordered σ L ∧
    sharpEMWordRows V A γ σ σ L L x a W W g Fixed Key Words Z α Y ∧
    ∀ h z, V.mem h o → ¬ V.mem h two → V.atPair f h z → V.atPair g h z

private theorem uniformJointColor (F two o A γ a W r d : Nat) :
    sharpEMUniform (fun V s => jointColor V (s F) (s two) (s o) (s A) (s γ)
      (s a) (s W) (s r) (s d)) := by
  unfold jointColor
  repeat first | apply sharp_actual_em_uniform_word_rows | apply sharpEMUniform.atPair
               | apply sharpEMUniform.orderedEq | apply sharpEMUniform.atom
               | apply sharpEMUniform.both | apply sharpEMUniform.some | apply sharpEMUniform.every
               | apply sharpEMUniform.neg | apply sharpEMUniform.imp

/-- One actual marked level witnesses both diagrams for an internal family
of original points. All the moving addresses in each assignment belong
to J. The threshold for blocks is chosen before the family and cap. -/
theorem sharp_actual_em_joint_rows (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ i, J i → V.Ordinal i ∧ V.mem γ i)
    (lim : ∀ i, J i → ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (blocks : longBlocks V J) (N : V.obj) :
    ∃ σ L X a W, (¬ V.AtMost X N) ∧ J a ∧
      SharpEMCandidateFacts V A γ (sharpEMWordWitness V γ σ σ L L) ∧
      ∀ x, V.mem x X → J x ∧ V.mem x a ∧
        ∃ g Fixed Key Words Z α Y,
          sharpEMWordRows V A γ σ σ L L x a W W g Fixed Key Words Z α Y ∧
          ∀ h, V.mem h V.omega → ¬ V.mem h (sharpTag V 2) → J (V.app g h) := by
  obtain ⟨k,ok,bound⟩ := sharp_actual_em_word_blocks_bound V A γ
  obtain ⟨P,types⟩ := sharp_actual_em_type_pool V
  obtain ⟨Q,words⟩ := sharp_actual_em_word_pool V A γ
  obtain ⟨D,prod⟩ := V.cartesian P Q
  obtain ⟨δ,od,large⟩ := sharp_actual_em_large_fiber V D N
  have cof := sharp_actual_em_receiver_cofinal og blocks
  obtain ⟨i,ji,wi⟩ := cof V.omega V.omega_ord
  let two := sharpTag V 2
  have lift (n : V.obj) (nw : V.mem n V.omega) : V.mem n (V.succ V.omega) :=
    (V.mem_succ _ _).mpr (.inl nw)
  have tw := lift _ (emCompiler_sharp_tag_natural V 2)
  obtain ⟨u,F,B,ou,_,iu,fm,rows,step⟩ :=
    sharp_actual_em_tuple_block ord blocks ji (sharp_em_succ_ordinal V.omega_ord) tw od ok
  obtain ⟨a,ja,ua⟩ := cof u ou
  obtain ⟨oa,ga⟩ := ord a ja
  have wa := oa.1 _ ua _ (ou.1 _ iu _ wi)
  obtain ⟨W,level,tr,aw,sub,ht⟩ := sharp_actual_em_history_level ag oa ga
  obtain ⟨O,C,E,S,cut,_⟩ := sharp_actual_em_cut_frame oa level
  obtain ⟨φ,sat⟩ := uniformJointColor 5 6 7 8 9 10 11 0 1
  obtain ⟨R,rel⟩ := V.relate δ D (push F (push two (push V.omega (push A (push γ (push a (V.env W)))))))
    (fun s => jointColor V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1)) ⟨φ,sat V⟩
  change V.Rel δ D R (jointColor V F two V.omega A γ a W) at rel
  have covers (r : V.obj) (rd : V.mem r δ) : ∃ d, V.mem d D ∧ V.atPair R r d := by
    have later := (rows r rd).1
    obtain ⟨g,assn,keep⟩ := sharp_actual_em_point_assignment_of_block aw (sub _ ga) later.1
      (fun n nw => ⟨sub _ (oa.1 _ ua _ (later.1.2 _ (lift _ nw)).1),
        ord _ (later.2.1 _ (lift n nw)).1.1⟩)
      (fun _ _ hn mn => later.2.2 _ _ (lift _ hn) (lift _ mn))
    obtain ⟨σ,t⟩ := actual_type_section V C S g
    have pair : sharpEMPairedRows V A γ σ σ (V.app (V.app F r) two) a W W g :=
      ⟨og,ag,⟨O,C,E,S,cut,assn,t⟩,⟨tr,aw,ht,fun _ h => ⟨a,W,oa,level,h⟩⟩,C,E,S,cut.2,assn,t⟩
    obtain ⟨Fixed,Key,Words,Z,α,Y,zw,_,_,_,gz,m⟩ := sharp_actual_em_mount_at_seed tr (sub _ ga) aw assn.1
    obtain ⟨L,ls⟩ := sharp_actual_em_word_section m.mounted C S
    have wr : sharpEMWordRows V A γ σ σ L L (V.app (V.app F r) two) a W W g Fixed Key Words Z α Y :=
      ⟨pair,lim _ ja,wa,zw,zw,⟨gz,m⟩,⟨_,_,_,cut.2,m.mounted,ls⟩,_,_,_,cut.2,m.mounted,ls⟩
    have dd := (prod (V.ordered σ L)).mpr ⟨σ,L,types _ _ _ _ _ _ _ cut.2 t,
      words _ _ _ _ _ _ _ _ _ _ _ _ m cut.2 ls,rfl⟩
    refine ⟨_,dd,(rel.2 _ _ rd dd).mpr ⟨_,_,σ,L,_,_,_,_,_,_,_,(fm.2 _ rd).2,
      (later.1.2 _ tw).2,rfl,wr,?_⟩⟩
    intro h z hw nt hz
    exact ((keep h hw nt).trans (map_at later.1 hz)) ▸ (assn.1.2 h hw).2
  obtain ⟨d,H,dd,fiber,size⟩ := large R covers
  obtain ⟨σ,L,_,_,rfl⟩ := (prod d).mp dd
  have hd : V.sub H δ := fun r rh => ((fiber _).mp rh).1
  obtain ⟨X,big,image⟩ := sharp_actual_em_tuple_image od fm tw size hd
    (fun _ rd => (rows _ rd).1.1) (fun _ _ rd td rt => (step _ _ rd td rt).1)
  have each (x : V.obj) (xx : V.mem x X) : J x ∧ V.mem k x ∧ V.mem x a ∧
      ∃ g Fixed Key Words Z α Y, sharpEMWordRows V A γ σ σ L L x a W W g Fixed Key Words Z α Y ∧
        ∀ h, V.mem h V.omega → ¬ V.mem h two → J (V.app g h) := by
    obtain ⟨r,rh,rfl⟩ := (image x).mp xx
    obtain ⟨rd,p⟩ := (fiber _).mp rh
    obtain ⟨later,high⟩ := rows r rd
    obtain ⟨f,y,σ',L',g,Fixed,Key,Words,Z,α,Y,rf,fy,eq,wr,keep⟩ := (rel.2 _ _ rd dd).mp p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    have ef := map_at fm rf
    subst f
    have ey := map_at later.1 fy
    subst y
    refine ⟨(later.2.1 _ tw).1.1,(high _ tw).2,oa.1 _ ua _ (later.1.2 _ tw).1,
      g,Fixed,Key,Words,Z,α,Y,wr,?_⟩
    intro h hw nt
    obtain ⟨_,_,_,_,_,assn,_⟩ := wr.1.2.2.1
    rw [map_at assn.1 (keep _ _ hw nt (later.1.2 _ (lift _ hw)).2)]
    exact (later.2.1 _ (lift _ hw)).1.1
  have nonempty : ∃ x, V.mem x X := Classical.byContradiction fun none =>
    big (sub_bound (fun x xx => (none ⟨x,xx⟩).elim))
  obtain ⟨x,xx⟩ := nonempty
  obtain ⟨jx,kx,_,g,Fixed,Key,Words,Z,α,Y,wr,_⟩ := each _ xx
  have point := sharp_actual_em_word_rows_iff.mpr ⟨_,_,_,_,_,_,_,_,_,_,wr⟩
  refine ⟨σ,L,X,a,W,big,ja,⟨og,ag,fun y py => ?_,bound _ _ _ _ x point kx⟩,fun y yy => ?_⟩
  · have p := sharp_actual_em_word_point_left py
    obtain ⟨_,_,oy,gy⟩ := sharp_actual_em_point_above p
    exact ⟨oy,gy,sharp_actual_em_point_limit (sharp_actual_em_word_point_left point) p (lim _ jx)⟩
  obtain ⟨jy,_,rest⟩ := each y yy
  exact ⟨jy,rest⟩

/-- A large internal intersection with the given class J. The candidate
facts concern all points of the same witness, including points outside X. -/
theorem sharp_actual_em_joint_points (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ i, J i → V.Ordinal i ∧ V.mem γ i)
    (lim : ∀ i, J i → ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (blocks : longBlocks V J) (N : V.obj) :
    ∃ σ L X, let w := sharpEMWordWitness V γ σ σ L L
      (¬ V.AtMost X N) ∧ (∀ x, V.mem x X → J x ∧ sharpEMWordPoint V A w x) ∧
      SharpEMCandidateFacts V A γ w := by
  obtain ⟨σ,L,X,_,_,big,_,facts,each⟩ := sharp_actual_em_joint_rows og ag ord lim blocks N
  refine ⟨σ,L,X,big,fun x xx => ?_,facts⟩
  obtain ⟨jx,_,_,_,_,_,_,_,_,wr,_⟩ := each _ xx
  exact ⟨jx,sharp_actual_em_word_rows_iff.mpr ⟨_,_,_,_,_,_,_,_,_,_,wr⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
