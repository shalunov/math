import TransTerms824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
variable {a b x y : M.obj} {f g : M.obj → M.obj}

noncomputable def intoN (i : M.obj) : O M := if e : nat M i then ⟨i,e⟩ else zero h
noncomputable def pc2 (a b : M.obj) := (pair h (intoN h a) (intoN h b)).val
noncomputable def projN (first : Bool) (i : M.obj) :=
  let e := decompose h (intoN h i)
  if first then (Classical.choose e).val else (Classical.choose (Classical.choose_spec e)).val

theorem pc_nat (a b : M.obj) : nat M (pc2 h a b) :=
  (pair h (intoN h a) (intoN h b)).property
theorem into_eq (na : nat M a) : intoN h a = ⟨a,na⟩ := dite_eq_left na
theorem pc_idx (na : nat M a) (nb : nat M b) : idx M a b (pc2 h a b) := by
  rw [pc2,into_eq h na,into_eq h nb]
  exact Indexed.index h ⟨_,na⟩ ⟨_,nb⟩
theorem pc_inj (na : nat M a) (nb : nat M b) (nx : nat M x) (ny : nat M y)
    (e : pc2 h a b = pc2 h x y) : a = x ∧ b = y :=
  Address.unique h (pc_idx h na nb) (e.symm ▸ pc_idx h nx ny)
theorem pc_start : pc2 h M.empty M.empty = M.empty :=
  Address.index_unique h (pc_idx h h.zero_nat h.zero_nat) (Address.empty_start h)
theorem proj_eq (s : Bool) (na : nat M a) (nb : nat M b) :
    projN h s (pc2 h a b) = if s then a else b := by
  have e := Classical.choose_spec (Classical.choose_spec (decompose h (intoN h (pc2 h a b))))
  have t : intoN h (pc2 h a b) = pair h ⟨a,na⟩ ⟨b,nb⟩ := by
    rw [into_eq h (pc_nat h a b)]
    apply Subtype.ext
    simp only [pc2,into_eq h na,into_eq h nb]
  have j := (pair_eq h).mp (e.symm.trans t)
  cases s
  · exact congrArg Subtype.val j.2
  · exact congrArg Subtype.val j.1

theorem tm_pc (u : termMap M f) (v : termMap M g) : termMap M (fun i => pc2 h (f i) (g i)) := by
  obtain ⟨F,m,e⟩ := u
  obtain ⟨G,n,r⟩ := v
  refine tm_by h (Run.F.fetch 3 2 (Run.F.fetch 5 3 (Syntax.index 7 1 0 2)))
    (push F (push G fun _ => M.omega)) ?_ (fun _ _ => pc_nat h ..)
  intro i ni y z
  simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,push,h.cell_app m ni,h.cell_app n ni,Run.F.exists_at]
  rw [index_ok h _ _ _ _ _ rfl,← e _ ni,← r _ ni]
  have a := pc_idx h (m.2 _ ni).1 (n.2 _ ni).1
  exact ⟨fun b => Address.index_unique h b a,fun w => w.symm ▸ a⟩

theorem tm_proj (u : termMap M f) (s : Bool) : termMap M (fun i => projN h s (f i)) := by
  obtain ⟨F,m,e⟩ := u
  have u' : RelIn M (fun i j => j.val = projN h s i.val) := by
    cases s
    · obtain ⟨E,g⟩ := Principal.snd_in h
      refine ⟨E,?_⟩
      intro i j
      obtain ⟨a,b,rfl⟩ := decompose h i
      rw [g,Principal.snd_eq]
      have v : pc2 h a.val b.val = (pair h a b).val := by rw [pc2,into_eq h a.property,into_eq h b.property]
      dsimp only
      rw [← v,proj_eq h false a.property b.property]
      exact ⟨congrArg Subtype.val,Subtype.ext⟩
    · obtain ⟨E,g⟩ := Principal.fst_in h
      refine ⟨E,?_⟩
      intro i j
      obtain ⟨a,b,rfl⟩ := decompose h i
      rw [g,Principal.fst_eq]
      have v : pc2 h a.val b.val = (pair h a b).val := by rw [pc2,into_eq h a.property,into_eq h b.property]
      dsimp only
      rw [← v,proj_eq h true a.property b.property]
      exact ⟨congrArg Subtype.val,Subtype.ext⟩
  have v (i) : nat M (projN h s i) := by
    unfold projN
    split <;> exact Subtype.property _
  obtain ⟨E,g⟩ := u'
  refine tm_by h (both (.mem 0 3) (Run.F.fetch 4 2 (cell 6 0 1))) (push M.omega (push F fun _ => E))
    ?_ (fun _ _ => v _)
  intro i ni y z
  simp only [Run.F.fetch,some_ok,both_ok,mem_ok,cell_ok _ h,push,h.cell_app m ni,Run.F.exists_at,← e i ni]
  exact ⟨fun ⟨ny,w⟩ => (g ⟨_,(m.2 _ ni).1⟩ ⟨_,ny⟩).mp w,
    fun r => ⟨r.symm ▸ v _,(g ⟨_,(m.2 _ ni).1⟩ ⟨_,r.symm ▸ v _⟩).mpr r⟩⟩
end Brief824.Degree
