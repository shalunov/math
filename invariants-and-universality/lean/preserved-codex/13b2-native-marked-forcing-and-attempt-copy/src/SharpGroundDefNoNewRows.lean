import SharpParserRowUpdate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {S : Set V.obj}

/-- An arbitrary extension Def row over checked U with its checked mark
is already a ground Def row. This handles all parser records and all
assignments in the actual extension, not only old root codes. -/
theorem sharp_ground_def_no_new_rows (M : Presentation O) (g : Generic O S)
    (U Par W : V.obj) (W' : (extension M g).obj)
    (old : sharpLiteralMarkedDef V Par U W)
    (new : sharpLiteralMarkedDef (extension M g) (check M g Par) (check M g U) W') :
    (extension M g).sub W' (check M g W) := by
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
  obtain ⟨node,hnode,eval⟩ := (nw A).mp hA
  obtain ⟨c,a,hc,ha,rfl⟩ := (N.nodes _).mp hnode
  obtain ⟨e,k,u,data,rk,uω,ce,decr,gr⟩ := ns.2.1 _ |>.mp hc
  subst c
  obtain ⟨p₀,e₀,k₀,u₀,C,b,pp,data₀,rk₀,u₀ω,uC,ue,gr₀,decr₀,reads,closed,hn,cb,bounds⟩ :=
    sharp_ground_rooted_parser_bounded M g ns.1 data rk gr decr uω
  have ep : p₀ = p := V.laws.ext p₀ p fun x => (pp x).trans (gs.1 x).symm
  subst p₀
  let nc (v : V.obj) := E.ordered (E.ordered e k) (j v)
  let gc (v : V.obj) := V.ordered (V.ordered e₀ k₀) v
  have inω (v : V.obj) (hv : V.mem v V.omega) : E.mem (j v) E.omega :=
    (sharp_ground_membership M g _ _).mpr hv
  have here (v : V.obj) (hv : V.mem v C) : V.mem v V.omega :=
    V.omega_ord.1 _ hn _ (cb _ hv)
  have ncode (v : V.obj) (hv : V.mem v C) : E.mem (nc v) N.C :=
    (ns.2.1 _).mpr ⟨e,k,j v,data,rk,inω _ (here _ hv),rfl,decr,gr⟩
  have gcode (v : V.obj) (hv : V.mem v C) : V.mem (gc v) G.C :=
    (gs.2.1 _).mpr ⟨e₀,k₀,v,data₀,rk₀,here _ hv,rfl,decr₀,gr₀⟩
  obtain ⟨R,matchR,root⟩ := sharp_actual_root_frame_match M g N G ns gs ncode gcode cb hn reads bounds
    (fun t v w hv h ht => (closed _ _ _ hv h).2 ht)
  have bE : E.mem (j b) E.omega := inω _ hn
  obtain ⟨a₀,ma₀,agree⟩ := sharp_replace_assignment_prefix M g (N.env _ ha) bE
  have a₀E := (genv _).mpr ma₀
  let J := sharp_check_frame M g G
  have compare (x : V.obj) (hx : V.mem x U) :
      (∃ d, V.atPair oldEntry (V.ordered (V.ordered (gc u₀) a₀) x) d ∧ V.mem d G.S) ↔
      (∃ d, E.atPair newEntry (E.ordered (E.ordered (nc u₀) a) (j x)) d ∧ E.mem d N.S) := by
    obtain ⟨z,hz,upd⟩ := G.closure a₀ x a₀E hx
    have xE := (sharp_ground_membership M g _ _).mpr hx
    obtain ⟨t,ht,upd'⟩ := N.closure a (j x) ha xE
    have zJ : E.mem (j z) J.E := (sharp_ground_membership M g _ _).mpr hz

    have s := sharp_prefix_push (N.env _ ha) (N.env _ ht) (J.env _ zJ) bE upd'
      ((sharp_ground_push_iff M g _ _ _).mpr upd) agree
    have cJ : E.mem (j (gc u₀)) J.C := (sharp_ground_membership M g _ _).mpr (gcode _ uC)
    have iff := sharp_paired_frame_truth N J matchR (ncode _ uC) cJ ht zJ (root _ uC) s
    have oldVal : E.mem (E.ordered (j (gc u₀)) (j z)) J.S ↔
        V.mem (V.ordered (gc u₀) z) G.S := by
      change E.mem (E.ordered (j (gc u₀)) (j z)) (j G.S) ↔ _
      rw [← sharp_check_ordered M g]
      exact sharp_ground_membership M g _ _
    exact (sharp_row_read_after_push G gin (gcode _ uC) a₀E hz hx upd).trans
      (oldVal.symm.trans (iff.symm.trans
        (sharp_row_read_after_push N nin (ncode _ uC) ha ht xE upd').symm))
  obtain ⟨B,cB⟩ := V.cut U (push oldEntry (push (V.ordered (gc u₀) a₀) (V.env G.S)))
    (fun s => ∃ d i, i = V.ordered (s 2) (s 0) ∧ V.atPair (s 1) i d ∧ V.mem d (s 3)) (by int16410)
  have exactB (x : V.obj) : V.mem x B ↔ V.mem x U ∧
      ∃ d, V.atPair oldEntry (V.ordered (V.ordered (gc u₀) a₀) x) d ∧ V.mem d G.S := by
    refine (cB x).trans ?_
    constructor
    · rintro ⟨hx,d,_,rfl,he,hd⟩
      exact ⟨hx,d,he,hd⟩
    · rintro ⟨hx,d,he,hd⟩
      exact ⟨hx,d,_,rfl,he,hd⟩
  have hB := (gw B).mpr ⟨_,(G.nodes _).mpr ⟨_,_,gcode _ uC,a₀E,rfl⟩,exactB⟩
  have eval' (x : E.obj) : E.mem x A ↔ E.mem x (j U) ∧
      ∃ d, E.atPair newEntry (E.ordered (E.ordered (nc u₀) a) x) d ∧ E.mem d N.S := by
    have un : nc u₀ = E.ordered (E.ordered e k) u := congrArg (E.ordered (E.ordered e k)) ue
    rw [un]
    exact eval x
  have eq : A = j B := by
    apply E.laws.ext
    intro x
    constructor
    · intro hx
      obtain ⟨xh,rd⟩ := (eval' x).mp hx
      obtain ⟨y,hy,rfl⟩ := ((extension_spec M g).1 _ _).mp xh
      exact (sharp_ground_membership M g _ _).mpr ((exactB _).mpr ⟨hy,(compare _ hy).mpr rd⟩)
    · intro hx
      obtain ⟨y,hy,rfl⟩ := ((extension_spec M g).1 _ _).mp hx
      obtain ⟨yu,rd⟩ := (exactB _).mp hy
      exact (eval' _).mpr ⟨(sharp_ground_membership M g _ _).mpr yu,(compare _ yu).mp rd⟩
  exact eq.symm ▸ (sharp_ground_membership M g _ _).mpr hB

end IU13B2.Dyadic.InternalTree.Loom
