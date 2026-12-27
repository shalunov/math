import O8111Rank

/-! A set-sized bound by Replacement over the position space. The union of the successors of the least entry ranks bounds all entries, even if the model omega is nonstandard. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b c : Γ → M.obj}
variable {O U G X α β : M.obj} {x y n d : N M} {p q : Plays M}

namespace Reach

theorem bound_exists (O : M.obj) : ∃ B, M.Ordinal B ∧ ∀ x, M.mem (rank O x) B := by
  let n := Num.norm (V.root M)
  let r := rankD O n
  obtain ⟨S,s⟩ := replace M.omega (f:=fun z => M.succ (rank O (asN M z)))
    (r.pair (r.pair r)).su
  have each (b) (h : M.mem b S) : M.Ordinal b := by
    obtain ⟨z,_,rfl⟩ := (s b).mp h
    exact succ_ord (rank_ordinal _ _)
  have o : M.Ordinal (M.sUnion S) :=
    Brief824.Relative.sup_ord (Packed.ambient_zf M) (S:=S) each
  refine ⟨_,o,fun x => (M.union_spec _ _).mpr ⟨M.succ (rank O x),?_,?_⟩⟩
  · exact (s _).mpr ⟨_,x.ok,by rw [asN_v]⟩
  exact (succ_mem _ _).mpr (.inl rfl)

theorem reached (o : M.Ordinal α) (e : ∀ x, M.mem (rank O x) α) (x : N M) :
    Stage O α x ↔ Won O x :=
  ⟨fun h => ⟨_,o,h⟩,fun h => stage_mono o (e x) (rank_spec h).2.1⟩

theorem stable (o : M.Ordinal α) (e : ∀ x, M.mem (rank O x) α) (x : N M) :
    Stage O (M.succ α) x ↔ Stage O α x := by
  rw [reached o e]
  exact ⟨fun h => ⟨_,succ_ord o,h⟩,
    fun h => stage_mono (succ_ord o) ((succ_mem _ _).mpr (.inl rfl)) ((reached o e x).mpr h)⟩

theorem closed (v : Valid x) (f : Force (Won O) x) : Won O x := by
  obtain ⟨B,o,e⟩ := bound_exists O
  have t := force_mono (Q:=Stage O B) (fun i => (reached o e i).mpr) f
  exact ⟨_,succ_ord o,(successor o O x).mpr (.inr ⟨v,t⟩)⟩

theorem goal (v : Hit O x) : Won O x := ⟨_,zero_ord M,(zero_stage O x).mpr v⟩

def Lower (O : M.obj) (x y : N M) := Won O y ∧ M.mem (rank O y) (rank O x)

theorem force_lower (h : Won O x) (m : ¬Hit O x) : Force (Lower O x) x := by
  have f := rank_spec h
  obtain ⟨b,e,t⟩ := (unfold_stage f.2.1).2.resolve_left m
  exact force_mono (Q:=Lower O x) (fun y s =>
    ⟨⟨_,below f.1 e,s⟩,rank_below f.1 e s⟩) t

/-- A concrete bounded table, its stabilized slice, and the least-rank
graph. The two rows at and immediately after the bound agree. -/
theorem attractor (O : M.obj) :
    ∃ B T X G : M.obj, M.Ordinal B ∧
      TableAt O (M.succ (M.succ B)) T ∧ Recurs O (M.succ (M.succ B)) T ∧
      M.sub X M.omega ∧ ExactSeq M G ∧
      ∀ x : N M, (M.mem x.v X ↔ Won O x) ∧
        (Cell T B x ↔ M.mem x.v X) ∧ (Cell T (M.succ B) x ↔ Cell T B x) ∧
        read M G x.v = rank O x ∧ M.mem (read M G x.v) B ∧
        (M.mem x.v X → Earliest O x (read M G x.v)) := by
  obtain ⟨B,o,e⟩ := bound_exists O
  obtain ⟨T,t,h⟩ := recursion (succ_ord (succ_ord o)) O
  obtain ⟨G,g,r⟩ := rank_graph O
  obtain ⟨X,s⟩ := sep M.omega (wonD O (Num.norm (V.root M)))
  refine ⟨B,T,X,G,o,t,h,fun _ a => ((s _).mp a).1,g,fun x => ?_⟩
  have l : M.mem B (M.succ (M.succ B)) :=
    (succ_mem _ _).mpr (.inr ((succ_mem _ _).mpr (.inl rfl)))
  have k : M.mem (M.succ B) (M.succ (M.succ B)) := (succ_mem _ _).mpr (.inl rfl)
  have m : M.mem x.v X ↔ Won O x := by rw [s,asN_v,and_iff_right x.ok]
  rw [r,t.readback,t.readback,and_iff_right l,and_iff_right k]
  exact ⟨m,(reached o e x).trans m.symm,stable o e x,rfl,e x,fun a => rank_spec (m.mp a)⟩

end Reach

end IU8111DC
