import G8111Language

/-! A set of all cover codes for two given trees, including both actual strategy maps. -/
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


def strategyBox (T : Tree M) := box M T.nodes T.alphabet

theorem stock_sub (T : Tree M) (r : Prop) (X : M.obj) :
    M.sub (stock T r X) (strategyBox T) := by
  intro x h
  have e := (stock_iff _ _ _ _).mp h
  exact e.1.bound (fun _ t => ((turns_iff _ _ _ _).mp t).1)

def levelBox (T U : Tree M) :=
  box M M.omega (box M (strategyBox T) (strategyBox U))

theorem Levels.bound {G : M.obj} (e : Levels T U r G) : M.mem G (levelBox T U) := by
  have b (n : N M) : Maps M (stock T r n.v) (strategyBox U) (read M G n.v) :=
    ⟨(e.maps n).1,fun s a => stock_sub U r n.v _ ((e.maps n).2 s a)⟩
  have d : Maps M M.omega (box M (strategyBox T) (strategyBox U)) G :=
    ⟨e.sequence,fun x h => (b ⟨x,h⟩).bound (stock_sub T r x)⟩
  exact d.bound (fun _ t => t)

def productBox (M : Model.{u}) (X Y : M.obj) := M.power (M.power (M.sUnion (M.pair X Y)))

theorem product_mem (a : M.mem x X) (b : M.mem y Y) :
    M.mem (M.ordered x y) (productBox M X Y) :=
  pair_bound ((M.union_spec _ _).mpr ⟨X,(M.pair_spec _ _ _).mpr (.inl rfl),a⟩)
    ((M.union_spec _ _).mpr ⟨Y,(M.pair_spec _ _ _).mpr (.inr rfl),b⟩)

def coverBox (T U : Tree M) :=
  productBox M (box M T.nodes U.nodes) (productBox M (levelBox T U) (levelBox T U))

theorem Cover.bound (c : Cover T U) : M.mem c.code (coverBox T U) := by
  have l := (c.levels True).bound
  have d := (c.levels False).bound
  simp only [chooseSide,ite_true,ite_false] at l d
  exact product_mem (c.projection.maps.bound (fun _ t => t)) (product_mem l d)

def covers (T U : Tree M) := Chart.part M (coverBox T U) (ValidCode T U)

theorem covers_iff (T U : Tree M) (x : M.obj) :
    M.mem x (covers T U) ↔ ∃ c : Cover T U, x = c.code := by
  rw [covers,Chart.part_spec (validD T U (V.root _)),valid_iff]
  exact ⟨And.right,fun ⟨c,h⟩ => ⟨h.symm ▸ c.bound,c,h⟩⟩

theorem cover_identity (T : Tree M) : M.mem (identity T).code (covers T T) :=
  (covers_iff _ _ _).mpr ⟨_,rfl⟩

theorem cover_composition (c : Cover T U) (d : Cover U R) :
    M.mem (c.comp d).code (covers T R) := (covers_iff _ _ _).mpr ⟨_,rfl⟩

theorem cover_codes_unique {c d : Cover T U} (h : c.code = d.code) : c = d := by
  obtain ⟨b,a⟩ := op_inj (M:=M) h
  obtain ⟨u,v⟩ := op_inj (M:=M) a
  cases c; cases d
  simp only at b u v
  cases b; cases u; cases v; rfl

end IU8111DC.TreeGame
