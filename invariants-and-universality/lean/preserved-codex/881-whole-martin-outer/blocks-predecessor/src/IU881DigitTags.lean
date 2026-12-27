import IU881ShearDigits
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

variable {r s t u : N M}

def star (w u : N M) := Level w u ∧ ∃ i, i < w ∧ look u i = 1

def tags (w : N M) := cut M M.omega (fun z => star w (asN M z))

theorem starD (w : N M) (v : Num A i) : D A (fun t => star w (i t)) := by
  apply D.and
  · apply D.exR
    exact v.up.eq (cylD (RV.view (V.last _)) (Num.const _))
  apply D.exN
  have j := Num.norm (V.last A)
  exact (j.lt (Num.const _)).and ((v.up.look j).eq (Num.const _))

theorem tags_mem (w : N M) (z : M.obj) : M.mem z (tags w) ↔ M.mem z M.omega ∧ star w (asN M z) :=
  mem_cut _ (starD w (Num.norm (V.root M))) _

theorem vector_bit {i' : N M} (v : Level w u) (h : i' < w) : look u i' = 0 ∨ look u i' = 1 := by
  obtain ⟨x,rfl⟩ := v
  rw [Cyl,look_tab (bitIn x) h]
  exact two_bits _ _

theorem vector_eq {v : N M} (p : Level w u) (q : Level w v)
    (e : ∀ i, i < w → look u i = look v i) : u = v := by
  obtain ⟨x,rfl⟩ := p
  obtain ⟨y,rfl⟩ := q
  apply cyl_eq
  intro i h
  exact (look_tab (bitIn x) h).symm.trans ((e i h).trans (look_tab (bitIn y) h))

def tagMap (w r s u : N M) := Cyl (tape (linear r s (look u))) w

theorem linearV (r s : N M) (v : Num A i) : FnV A (fun t => linear r s (look (i t))) := by
  have j := Num.norm (V.last A)
  exact Num.cond (j.eq (Num.const r)) ((v.up.look (Num.const r)).bx (v.up.look (Num.const s)))
    (v.up.look j)

theorem tagV (w r s : N M) (v : Num A i) : Num A (fun t => tagMap w r s (i t)) :=
  cylD (linearV r s v).tape (Num.const _)

theorem tag_level (w r s u : N M) : Level w (tagMap w r s u) := ⟨_,rfl⟩

theorem tag_read (r s : N M) (v : Level w u) {i : N M} (h : i < w) :
    look (tagMap w r s u) i = linear r s (look u) i := by
  have g := (linearV r s (A:=base M) (Num.const u)).internal M.empty
  rw [tagMap,Cyl,look_tab (bitIn _) h,g.bit_tape,linear]
  split
  · exact bx_normal _ _
  rcases vector_bit v h with e|e <;> rw [e] <;> simp

theorem tag_inverse (p : r < w) (q : s < w) (e : r ≠ s) (v : Level w u) :
    tagMap w r s (tagMap w r s u) = u := by
  apply vector_eq (tag_level _ _ _ _) v
  intro i h
  rw [tag_read _ _ (tag_level _ _ _ _) h,linear]
  split
  · rename_i g
    subst i
    rw [tag_read _ _ v p,tag_read _ _ v q,linear,linear,ite_eq_left rfl,ite_eq_right (Ne.symm e),bxlaw]
    rcases vector_bit v p with a|a <;> simp [a]
  rename_i g
  rw [tag_read _ _ v h,linear,ite_eq_right g]

theorem tag_star (p : r < w) (q : s < w) (e : r ≠ s) (v : star w u) :
    star w (tagMap w r s u) := by
  refine ⟨tag_level _ _ _ _,?_⟩
  apply Classical.byContradiction
  intro bad
  have y := tag_level w r s u
  have o (i) (h : i < w) : look (tagMap w r s u) i = 0 :=
    (vector_bit y h).resolve_right (fun t => bad ⟨i,h,t⟩)
  obtain ⟨i,h,g⟩ := v.2
  rw [← tag_inverse p q e v.1,tag_read _ _ y h,linear,o r p,o s q,o i h] at g
  simp [bx,Ne.symm nz] at g

def tagGraph (w r s : N M) := graphOn M (tags w) (fun z => (tagMap w r s (asN M z)).v)

theorem tag_graph (p : r < w) (q : s < w) (e : r ≠ s) :
    Maps M (tags w) (tags w) (tagGraph w r s) ∧
    ∀ u, star w u → read M (tagGraph w r s) u.v = (tagMap w r s u).v ∧
      star w (tagMap w r s u) ∧ tagMap w r s (tagMap w r s u) = u := by
  have y := (tagV w r s (Num.norm (V.root M))).v
  refine ⟨maps_graph y (fun z h => ?_),fun u v => ⟨?_,tag_star p q e v,tag_inverse p q e v.1⟩⟩
  · rw [tags_mem,asN_v]
    exact ⟨N.ok _,tag_star p q e ((tags_mem _ _).mp h).2⟩
  have h : M.mem u.v (tags w) := (tags_mem _ _).mpr ⟨u.ok,by rwa [asN_v]⟩
  rw [tagGraph,rd_graph y h,asN_v]

end IU881.Freeze.Block
