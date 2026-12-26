import IU641FOEmbedding

/-! Internal simultaneous escape from the partial graph of exceptional
labels. Each row can specify at most one such label. The graph need not
have a code for an enumeration of its domain or a choice of representatives. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

def labelBit (M : Model.{u}) (q : M.obj) (i : N M) :=
  ∃ y, M.mem y q ∧ Column M (read M y M.empty) 0 i

theorem labelBit_iff {M : Model.{u}} {x : M.obj} (hx : M.mem x (cantor M)) (i : N M) :
    labelBit M (cls3 M (constant M x)) i ↔ Column M x 0 i := by
  have row0 : read M (constant M x) M.empty = x := seq_read (constant_spec M x) 0
  constructor
  · rintro ⟨y,hy,h⟩
    have e := ((cls3_spec M _ _).mp hy).2 0
    change E0 M (read M (constant M x) M.empty) _ at e
    rw [row0] at e
    exact respects (E0_symm e) 0 i h
  · intro h
    exact ⟨_,(cls3_spec M _ _).mpr ⟨constant_over hx,fun _ => E0_refl M _⟩,by rwa [row0]⟩

/-- A single genuine representative in the model avoids every label in
an internally specified partial list. This is the diagonal step, independent
of the separate regularity argument that must supply the exceptional fibers. -/
theorem simultaneous_escape (M : Model.{u}) (L : M.obj)
    (single : ∀ i : N M, ∀ q r, M.atPair L i.v q → M.atPair L i.v r → q = r) :
    ∃ z, M.mem z (grid M) ∧ M.mem (cls3 M z) (X3 M) ∧
      ∀ i : N M, ¬ M.atPair L i.v (cls3 M z) := by
  let d (v : M.obj) := ¬ labelBit M (read M L v) (asN M v)
  obtain ⟨a,ha⟩ := sep M.omega (p:=d) (by unfold d labelBit Column; fd)
  have ac : M.mem a (cantor M) := (M.power_spec _ _).mpr fun v h => ((ha v).mp h).1
  obtain ⟨x,hx,eq⟩ := decode_onto (M:=M) (y:=constant M a) (constant_over ac)
  have first : row M x 0 = a := by
    rw [← seq_read (decode_spec M x) 0,eq,seq_read (constant_spec M a)]
  have mem : M.mem (constant M x) (grid M) := constant_over hx
  refine ⟨_,mem,(X3_spec M _).mpr ⟨_,mem,rfl⟩,?_⟩
  intro i hi
  have val : read M L i.v = cls3 M (constant M x) :=
    pick_spec (p:=M.atPair L i.v) hi (fun r hr => single i r _ hr hi)
  have diag := ha i.v
  unfold d at diag
  rw [and_iff_right i.ok,asN_v,val,labelBit_iff hx] at diag
  have own := row_spec M x 0 i.v
  rw [first,and_iff_right i.ok,asN_v] at own
  have neg : ¬ M.mem i.v a := fun h => (diag.mp h) (own.mp h)
  exact neg (diag.mpr (fun e => neg (own.mpr e)))

end IU641.FO
