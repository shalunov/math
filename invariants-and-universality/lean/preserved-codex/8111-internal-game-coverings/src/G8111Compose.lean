import G8111Levels

/-! Identity and composition on each player's internal strategy levels. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}
variable {T U R : Tree M} {r : Prop} {q t : M.obj}


variable {G H : M.obj}

def unity (M : Model.{u}) (X : M.obj) := draw M X (fun x => x)

theorem unity_map (M : Model.{u}) (X : M.obj) : Maps M X X (unity M X) :=
  (draw_spec X (V.root M)).maps fun _ h => h

theorem unity_get (h : M.mem x X) : read M (unity M X) x = x :=
  (draw_spec X (V.root M)).get h

def chain (M : Model.{u}) (X G H : M.obj) :=
  draw M X (fun x => read M H (read M G x))

theorem chain_map (e : Maps M X Y G) (v : Maps M Y Z H) : Maps M X Z (chain M X G H) :=
  (draw_spec X ((V.const H).rd ((V.const G).rd (V.root M)))).maps fun x h =>
    v.2 _ (e.2 x h)

theorem chain_get (G H : M.obj) (v : M.mem x X) :
    read M (chain M X G H) x = read M H (read M G x) :=
  (draw_spec X ((V.const H).rd ((V.const G).rd (V.root M)))).get v

def rows (M : Model.{u}) (F : N M → M.obj) := draw M M.omega (fun x => F (asN M x))

theorem rows_spec {F : N M → M.obj} (v : V (base M) (fun x => F (asN M x))) :
    Exact M M.omega (read M (rows M F)) (rows M F) ∧
    ∀ n : N M, read M (rows M F) n.v = F n := by
  have e := draw_spec M.omega v
  refine ⟨fun z => (e z).trans ?_,fun n => (e.get n.ok).trans (congrArg F (asN_v n))⟩
  exact exists_congr fun x => and_congr_right fun h => by rw [rows,e.get h]

def identityLevels (T : Tree M) (r : Prop) :=
  rows M (fun n => unity M (stock T r n.v))

theorem identity_rows (T : Tree M) (r : Prop) :
    Exact M M.omega (read M (identityLevels T r)) (identityLevels T r) ∧
    ∀ n : N M, read M (identityLevels T r) n.v = unity M (stock T r n.v) :=
  rows_spec (F:=fun n => unity M (stock T r n.v))
    (drawD (F:=fun _ x => x) (stockD T r (Num.norm (V.root M)).v) (V.last _))

theorem identity_send (a : Legal T r n.v s) : send (identityLevels T r) n s = s := by
  rw [send,(identity_rows T r).2,unity_get ((stock_iff _ _ _ _).mpr a)]

theorem identity_levels (T : Tree M) (r : Prop) : Levels T T r (identityLevels T r) := by
  refine ⟨(identity_rows T r).1,fun n => ?_,fun n s a m l => ?_⟩
  · rw [(identity_rows T r).2]; exact unity_map _ _
  rw [identity_send a,identity_send (a.trimmed (sub_of_le l))]

theorem identity_whole (a : Strategy T r s) :
    whole T T r (identityLevels T r) s = s := by
  have e := identity_levels T r
  apply strategy_ext (e.whole_legal a) a
  intro n
  rw [e.readback a,identity_send (Legal.trimmed a (down n))]

def compositeLevels (T : Tree M) (r : Prop) (G H : M.obj) :=
  rows M (fun n => chain M (stock T r n.v) (read M G n.v) (read M H n.v))

theorem composite_rows (T : Tree M) (r : Prop) (G H : M.obj) :
    Exact M M.omega (read M (compositeLevels T r G H)) (compositeLevels T r G H) ∧
    ∀ n : N M, read M (compositeLevels T r G H) n.v =
      chain M (stock T r n.v) (read M G n.v) (read M H n.v) := by
  apply rows_spec (F:=fun n => chain M (stock T r n.v) (read M G n.v) (read M H n.v))
  let l := (Num.norm (V.root M)).v
  exact drawD (F:=fun z x => read M (read M H (asN M z).v) (read M (read M G (asN M z).v) x))
    (stockD T r l) (((V.const H).rd l).up.rd (((V.const G).rd l).up.rd (V.last _)))

theorem composite_send (G H : M.obj) (a : Legal T r n.v s) :
    send (compositeLevels T r G H) n s = send H n (send G n s) := by
  rw [send,(composite_rows _ _ _ _).2,chain_get _ _ ((stock_iff _ _ _ _).mpr a)]
  rfl

theorem Levels.comp (e : Levels T U r G) (d : Levels U R r H) :
    Levels T R r (compositeLevels T r G H) := by
  refine ⟨(composite_rows _ _ _ _).1,fun n => ?_,fun n s a m l => ?_⟩
  · rw [(composite_rows _ _ _ _).2]; exact chain_map (e.maps n) (d.maps n)
  rw [composite_send _ _ a,d.coherent _ _ (e.legal a) _ l,e.coherent _ _ a _ l,
    composite_send _ _ (a.trimmed (sub_of_le l))]

theorem Levels.comp_whole (e : Levels T U r G) (d : Levels U R r H) (a : Strategy T r s) :
    whole T R r (compositeLevels T r G H) s = whole U R r H (whole T U r G s) := by
  apply strategy_ext ((e.comp d).whole_legal a) (d.whole_legal (e.whole_legal a))
  intro n
  rw [(e.comp d).readback a,d.readback (e.whole_legal a),e.readback a,
    composite_send _ _ (Legal.trimmed a (down n))]

end IU8111DC.TreeGame
