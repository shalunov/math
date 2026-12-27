import G8111Choice

/-! Concrete cover codes, extensionality, and the unit and associativity laws on the actual graphs. -/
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


variable {G H : M.obj} {Vt : Tree M}

theorem exact_sequence (M : Model.{u}) (G : M.obj) :
    Exact M M.omega (read M G) G ↔ ExactSeq M G := by
  have e (z : M.obj) :
      (∃ x, M.mem x M.omega ∧ z = M.ordered x (read M G x)) ↔
        ∃ i : N M, z = M.ordered i.v (read M G i.v) :=
    ⟨fun ⟨x,h,a⟩ => ⟨⟨x,h⟩,a⟩,fun ⟨i,a⟩ => ⟨_,i.ok,a⟩⟩
  exact ⟨fun a z => (a z).trans (e z),fun a z => (a z).trans (e z).symm⟩

theorem Levels.ext (a : Levels T U r G) (b : Levels T U r H)
    (l : ∀ (n : N M) s, Legal T r n.v s → send G n s = send H n s) : G = H := by
  have row (n : N M) : read M G n.v = read M H n.v :=
    (a.maps n).ext (b.maps n) fun s h => l n s ((stock_iff _ _ _ _).mp h)
  apply M.ext
  intro z
  rw [(exact_sequence M G).mp a.sequence z,(exact_sequence M H).mp b.sequence z]
  exact exists_congr fun n => by rw [row n]

def Cover.code (c : Cover T U) := M.ordered c.node (M.ordered c.first c.second)

theorem Cover.unpack (c : Cover T U) :
    firstObj M c.code = c.node ∧ firstObj M (secondObj M c.code) = c.first ∧
    secondObj M (secondObj M c.code) = c.second := by
  simp only [Cover.code,fst_pair,snd_pair,and_self]

theorem Cover.ext {c d : Cover T U}
    (h : ∀ f, M.mem f T.nodes → read M c.node f = read M d.node f)
    (l : ∀ r (n : N M) s, Legal T r n.v s →
      send (c.table r) n s = send (d.table r) n s) : c = d := by
  have e := c.projection.maps.ext d.projection.maps h
  have a (r : Prop) : c.table r = d.table r :=
    (c.levels r).ext (d.levels r) (l r)
  have u : c.first = d.first := by simpa only [Cover.table,chooseSide,ite_true] using a True
  have v : c.second = d.second := by simpa only [Cover.table,chooseSide,ite_false] using a False
  cases c; cases d
  simp only at e u v
  cases e; cases u; cases v; rfl

theorem Cover.comp_node (c : Cover T U) (d : Cover U R) (a : M.mem f T.nodes) :
    read M (c.comp d).node f = read M d.node (read M c.node f) := chain_get _ _ a

theorem identity_node (a : M.mem f T.nodes) : read M (identity T).node f = f :=
  unity_get a

theorem identity_level (h : Legal T r n.v s) :
    send ((identity T).table r) n s = s := by
  have u : (identity T).table r = identityLevels T r := id_table _ _
  rw [u,identity_send h]

theorem Cover.left_unit (c : Cover T U) : (identity T).comp c = c := by
  apply Cover.ext
  · intro f a
    rw [Cover.comp_node _ _ a,identity_node a]
  intro r n s h
  rw [Cover.comp_send _ _ h,identity_level h]

theorem Cover.right_unit (c : Cover T U) : c.comp (identity U) = c := by
  apply Cover.ext
  · intro f a
    rw [Cover.comp_node _ _ a,identity_node (T:=U) (c.projection.maps.2 _ a)]
  intro r n s h
  have v : Legal U r n.v (send (c.table r) n s) := (c.levels r).legal h
  rw [Cover.comp_send _ _ h,identity_level v]

theorem Cover.assoc (c : Cover T U) (d : Cover U R) (e : Cover R Vt) :
    (c.comp d).comp e = c.comp (d.comp e) := by
  apply Cover.ext
  · intro f a
    rw [Cover.comp_node _ _ a,Cover.comp_node _ _ a,Cover.comp_node _ _ a,
      Cover.comp_node _ _ (c.projection.maps.2 _ a)]
  intro r n s h
  have v : Legal U r n.v (send (c.table r) n s) := (c.levels r).legal h
  rw [Cover.comp_send _ _ h,Cover.comp_send _ _ h,Cover.comp_send _ _ h,
    Cover.comp_send _ _ v]

end IU8111DC.TreeGame
