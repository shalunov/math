import IU921WitnessBounds
open Set Filter Topology
open InvariantsUniversality.RowPermutation (Ω)

namespace InvariantsUniversality.TypicalConstantSelection

theorem pref_mono {α : Type} (x : ℕ → α) {n m : ℕ} (h : n ≤ m) :
    pref x n <+: pref x m := by
  rw [List.prefix_iff_eq_take,plen,ptake _ h]

theorem cell_closed (s : Bits) : IsClosed (cell s) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨_,?_,cell_open _,cell_pref x s.length⟩
  intro z hz h
  change pref (flat z) s.length = s at h
  exact hx ((pref_eq.mpr (cell_mem.mp hz)).symm.trans h)

theorem smaller_patch {U : Set Ω} (hu : IsOpen U) {x : Ω} (hx : x ∈ U)
    {s : Bits} (hs : x ∈ cell s) (k : ℕ) :
    ∃ t, s <+: t ∧ k ≤ t.length ∧ cell t ⊆ U := by
  obtain ⟨n,hn⟩ := patch ((hu.preimage tapes.symm.continuous).mem_nhds
    (show flat x ∈ tapes.symm ⁻¹' U from show unflat (flat x) ∈ U by simpa))
  let m := max n (max k s.length)
  refine ⟨pref (flat x) m,?_,by simp [m],?_⟩
  · have h : s.length ≤ m := le_max_of_le_right (le_max_right _ _)
    exact (show pref (flat x) s.length = s from hs) ▸ pref_mono (flat x) h
  · intro z hz
    have hh : unflat (flat z) ∈ U := hn (PiNat.mem_cylinder_iff.mpr fun i hi =>
      cell_mem.mp hz i (hi.trans_le (le_max_left _ _)))
    simpa using hh

def Strong (S : Set Ω) (s : Bits) : Prop :=
  ∀ t : Bits, s <+: t → ¬IsMeagre (cell t ∩ S)

theorem strong_patch (S : Set Ω) (s : Bits) (k : ℕ) (h : ¬IsMeagre (cell s ∩ S)) :
    ∃ t, s <+: t ∧ k ≤ t.length ∧ Strong S t := by
  let B := {u | IsMeagre (cell u ∩ S)}
  let V := ⋃ u ∈ B, cell u
  have me : IsMeagre (V ∩ S) := by
    rw [show V = _ from rfl, iUnion_inter]
    exact isMeagre_iUnion fun u => by
      rw [iUnion_inter]
      exact isMeagre_iUnion fun hu => hu
  by_contra no
  have hd : Dense ((cell s)ᶜ ∪ V) := by
    apply dense_iff_inter_open.mpr
    rintro U hu ⟨x,hx⟩
    by_cases hs : x ∈ cell s
    · obtain ⟨t,ht,hk,htU⟩ := smaller_patch hu hx hs k
      have n : ¬Strong S t := fun a => no ⟨t,ht,hk,a⟩
      unfold Strong at n
      push Not at n
      obtain ⟨u,htu,hm⟩ := n
      obtain ⟨z,hz⟩ := cell_ne u
      exact ⟨z,htU (cell_sub htu hz),Or.inr (mem_iUnion₂.mpr ⟨u,hm,hz⟩)⟩
    · exact ⟨x,hx,Or.inl hs⟩
  have ho : IsOpen V := isOpen_biUnion fun u _ => cell_open u
  have ev := residual_of_dense_open ((cell_closed s).isOpen_compl.union ho) hd
  apply h
  change (cell s ∩ S)ᶜ ∈ residual Ω
  have hh : (V ∩ S)ᶜ ∈ residual Ω := me
  filter_upwards [ev,hh] with x hx hn
  exact fun p => hx.elim (fun a => a p.1) (fun a => hn ⟨a,p.2⟩)

abbrev Node := Bits × Word

def Proper (T : Test) (y : Baire) (p : Node) : Prop :=
  p.2.length ≤ p.1.length ∧
    ∀ i ≤ p.2.length, T ((p.1.take i,pref y i),p.2.take i)

def Extends (p : Node) (a : Bits) (q : Node) : Prop :=
  (p.1 ++ a) <+: q.1 ∧ p.2 <+: q.2 ∧ q.2.length = p.2.length + 1

def DenseCode (T : Test) (y : Baire) (g : ℕ → Node) : Prop :=
  ∀ i, Proper T y (g i) ∧ ∀ a : Bits, ∃ j, Extends (g i) a (g j)

def branch (T : Test) (y : Baire) (v : Word) : Set Ω :=
  {x | ∃ w : Baire, pref w v.length = v ∧ ∀ n, Pass T x y w n}

theorem code_of_typical (T : Test) (y : Baire)
    (h : ∀ᶠ x in residual Ω, ∃ w, ∀ n, Pass T x y w n) :
    ∃ g, DenseCode T y g := by
  let A : Set Node := {p | p.2.length ≤ p.1.length ∧ Strong (branch T y p.2) p.1}
  have ne : A.Nonempty := by
    refine ⟨([],[]),le_rfl,fun s _ hm => not_isMeagre_of_isOpen (cell_open s) (cell_ne _) ?_⟩
    have e : (cell s ∩ branch T y [])ᶜ ∈ residual Ω := hm
    change (cell s)ᶜ ∈ residual Ω
    filter_upwards [h,e] with x hx hn
    obtain ⟨w,hw⟩ := hx
    exact fun hs => hn ⟨hs,w,rfl,hw⟩
  obtain ⟨g,eg⟩ := (to_countable A).exists_eq_range ne
  refine ⟨g,fun i => ?_⟩
  have hi : g i ∈ A := eg.symm ▸ mem_range_self i
  obtain ⟨le,st⟩ := hi
  constructor
  · obtain ⟨x,hx,w,hw,hp⟩ := nonempty_of_not_isMeagre (st _ List.prefix_rfl)
    refine ⟨le,fun n hn => ?_⟩
    have eq : pref (flat x) (g i).1.length = (g i).1 := hx
    have e1 := congrArg (List.take n) eq
    have e2 := congrArg (List.take n) hw
    rw [ptake _ (hn.trans le)] at e1
    rw [ptake _ hn] at e2
    rw [← e1, ← e2]
    exact hp n
  · intro a
    let s := (g i).1 ++ a
    let v := (g i).2
    have large := st s (List.prefix_append _ _)
    have m : ∃ k : ℕ, ¬IsMeagre (cell s ∩ branch T y (v ++ [k])) := by
      by_contra! small
      apply large
      apply (isMeagre_iUnion small).mono
      rintro x ⟨hx,w,hw,hp⟩
      refine mem_iUnion.mpr ⟨w v.length,hx,w,?_,hp⟩
      change pref w v.length = v at hw
      simp only [List.length_append,List.length_cons,List.length_nil,zero_add]
      exact (show pref w (v.length+1) = pref w v.length ++ [w v.length] by
        simp [pref,List.range_succ]).trans (by rw [hw])
    obtain ⟨k,hk⟩ := m
    obtain ⟨t,ht,hl,hb⟩ := strong_patch _ _ (v ++ [k]).length hk
    have mem : (t,v ++ [k]) ∈ A := ⟨hl,hb⟩
    obtain ⟨j,hj⟩ := eg ▸ mem
    refine ⟨j,?_⟩
    rw [hj]
    exact ⟨ht,List.prefix_append _ _,by simp [v]⟩

end InvariantsUniversality.TypicalConstantSelection
