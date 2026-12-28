import SharpCheckLiteralParser
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {S : Set V.obj}

/-- Every old marked Def row remains a marked Def row in the actual
extension, whose full grammar and assignment universe may be larger. -/
theorem sharp_ground_def_old_rows (M : Presentation O) (g : Generic O S)
    (U Par W : V.obj) (W' : (extension M g).obj)
    (old : sharpLiteralMarkedDef V Par U W)
    (new : sharpLiteralMarkedDef (extension M g) (check M g Par) (check M g U) W') :
    (extension M g).sub (check M g W) W' := by
  let E := extension M g
  let j := check M g
  obtain ⟨p,G,oldEntry,Z,gs,oldZ,genv,gin,gw⟩ := sharp_native_parser_frame V U Par
  obtain ⟨p',N,newEntry,Z',ns,newZ,nenv,nin,nw⟩ := sharp_native_parser_frame E (j U) (j Par)
  obtain ⟨c0,cdef,uniq⟩ := sharp_literal_marked_def_exists_unique V Par U
  obtain ⟨c1,cdef',uniq'⟩ := sharp_literal_marked_def_exists_unique E (j Par) (j U)
  have ew : W = Z := (uniq _ old).trans (uniq _ oldZ).symm
  have ew' : W' = Z' := (uniq' _ new).trans (uniq' _ newZ).symm
  subst W
  subst W'
  intro A hA
  obtain ⟨B,hB,rfl⟩ := ((extension_spec M g).1 _ _).mp hA
  obtain ⟨node,hnode,eval⟩ := (gw B).mp hB
  obtain ⟨c,a,hc,ha,rfl⟩ := (G.nodes _).mp hnode
  obtain ⟨e,k,u,data,rk,uω,ce,decr,gr⟩ := gs.2.1 _ |>.mp hc
  subst c
  obtain ⟨C,b,uC,hb,cb,allReads⟩ := sharp_rooted_literal_reads gs.1 data rk gr decr uω
  let nc (v : V.obj) := E.ordered (E.ordered (j e) (j k)) (j v)
  let gc (v : V.obj) := V.ordered (V.ordered e k) v
  have inω (v : V.obj) (hv : V.mem v V.omega) : E.mem (j v) E.omega :=
    (sharp_ground_membership M g _ _).mpr hv
  have here (v : V.obj) (hv : V.mem v C) : V.mem v V.omega :=
    V.omega_ord.1 _ hb _ (cb _ hv)
  have pp : j p = p' := by
    have jp : E.Product E.omega E.omega (j p) := sharp_ground_product M g gs.1
    exact E.laws.ext _ _ fun x => (jp x).trans (ns.1 x).symm
  have jm : E.Map (j e) E.omega (E.power p') := pp ▸ sharp_check_parser_table_map M g data
  have jrk : E.Map (j k) E.omega E.omega := (sharp_original_map_iff M g _ _ _).mp rk
  have jd : sharpParserRanks E (sharpChildrenTags E) (j e) (j k) := sharp_check_literal_ranks M g decr
  have jg : sharpCodeGrammar E E.omega (sharpLiteralMasks E) (j e) := sharp_check_literal_grammar M g gr
  have ncode (v : V.obj) (hv : V.mem v C) : E.mem (nc v) N.C :=
    (ns.2.1 _).mpr ⟨j e,j k,j v,jm,jrk,inω _ (here _ hv),rfl,jd,jg⟩
  have gcode (v : V.obj) (hv : V.mem v C) : V.mem (gc v) G.C :=
    (gs.2.1 _).mpr ⟨e,k,v,data,rk,here _ hv,rfl,decr,gr⟩
  obtain ⟨R,matchR,root⟩ := sharp_actual_root_frame_match M g N G ns gs ncode gcode cb hb
    (fun t i v _ _ _ => (sharp_check_tag_at M g e t i v).symm)
    (fun t i v hi rd => (allReads t i v hi ((sharp_check_tag_at M g _ _ _ _).mp rd)).2.1)
    (fun t i v hi rd => (allReads t i v hi rd).2.2)
  let J := sharp_check_frame M g G
  have aJ : E.mem (j a) J.E := (sharp_ground_membership M g _ _).mpr ha
  have aN : E.mem (j a) N.E := (nenv _).mpr (J.env _ aJ)
  have bE : E.mem (j b) E.omega := inω _ hb
  have compare (x : V.obj) (hx : V.mem x U) :
      (∃ d, V.atPair oldEntry (V.ordered (V.ordered (gc u) a) x) d ∧ V.mem d G.S) ↔
      (∃ d, E.atPair newEntry (E.ordered (E.ordered (nc u) (j a)) (j x)) d ∧ E.mem d N.S) := by
    obtain ⟨z,hz,upd⟩ := G.closure a x ha hx
    have xE := (sharp_ground_membership M g _ _).mpr hx
    obtain ⟨t,ht,upd'⟩ := N.closure (j a) (j x) aN xE
    have zJ : E.mem (j z) J.E := (sharp_ground_membership M g _ _).mpr hz
    have s := sharp_prefix_push (N.env _ aN) (N.env _ ht) (J.env _ zJ) bE upd'
      ((sharp_ground_push_iff M g _ _ _).mpr upd) (fun _ _ _ => Iff.rfl)
    have cJ : E.mem (j (gc u)) J.C := (sharp_ground_membership M g _ _).mpr (gcode _ uC)
    have iff := sharp_paired_frame_truth N J matchR (ncode _ uC) cJ ht zJ (root _ uC) s
    have oldVal : E.mem (E.ordered (j (gc u)) (j z)) J.S ↔
        V.mem (V.ordered (gc u) z) G.S := by
      change E.mem (E.ordered (j (gc u)) (j z)) (j G.S) ↔ _
      rw [← sharp_check_ordered M g]
      exact sharp_ground_membership M g _ _
    exact (sharp_row_read_after_push G gin (gcode _ uC) ha hz hx upd).trans
      (oldVal.symm.trans (iff.symm.trans
        (sharp_row_read_after_push N nin (ncode _ uC) aN ht xE upd').symm))
  have read (x : E.obj) : E.mem x (j B) ↔ E.mem x (j U) ∧
      ∃ d, E.atPair newEntry (E.ordered (E.ordered (nc u) (j a)) x) d ∧ E.mem d N.S := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := ((extension_spec M g).1 _ _).mp hx
      obtain ⟨yu,rd⟩ := (eval y).mp hy
      exact ⟨(sharp_ground_membership M g _ _).mpr yu,(compare y yu).mp rd⟩
    · rintro ⟨hx,rd⟩
      obtain ⟨y,yu,rfl⟩ := ((extension_spec M g).1 _ _).mp hx
      exact (sharp_ground_membership M g _ _).mpr ((eval y).mpr ⟨yu,(compare y yu).mpr rd⟩)
  exact (nw _).mpr ⟨_,(N.nodes _).mpr ⟨_,_,ncode _ uC,aN,rfl⟩,read⟩

theorem sharp_marked_def_absolute (M : Presentation O) (g : Generic O S)
    (U Par W : V.obj) (W' : (extension M g).obj)
    (old : sharpLiteralMarkedDef V Par U W)
    (new : sharpLiteralMarkedDef (extension M g) (check M g Par) (check M g U) W') :
    W' = check M g W :=
  (extension M g).laws.ext _ _ fun x => ⟨
    sharp_ground_def_no_new_rows M g U Par W W' old new x,
    sharp_ground_def_old_rows M g U Par W W' old new x⟩

theorem sharp_marked_def_base_absolute (M : Presentation O) (g : Generic O S)
    (U Par W : V.obj) (W' : (extension M g).obj)
    (old : sharpMarkedDefBase V Par U W)
    (new : sharpMarkedDefBase (extension M g) (check M g Par) (check M g U) W') :
    W' = check M g W := by
  rcases old with ⟨rfl,rfl⟩|⟨ne,old⟩
  · rcases new with ⟨_,rfl⟩|⟨ne',_⟩
    · exact (sharp_ground_pair M g _ _).symm
    · exact (ne' rfl).elim
  · rcases new with ⟨h,_⟩|⟨_,nw⟩
    · exact (ne ((extension_spec M g).2.1 h)).elim
    · exact sharp_marked_def_absolute M g U Par W W' old nw

end IU13B2.Dyadic.InternalTree.Loom
