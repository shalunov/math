import KoebeWork.FaceCount

/-! Exactness of additive dart labels on the combinatorial sphere.
Choose a primal tree and integrate along it. Its complement connects the dual:
a nonconstant face partition would cut out a nonempty forest without a leaf.
Euler's identity makes that complement a dual tree. A nonzero residual on
the dual tree would again give a leaf, contradicting the triangle equation. -/

namespace PlanarHost.PackingData

open SimpleGraph Finset
open scoped Classical
noncomputable section
universe u w
variable {V : Type u} {G : SimpleGraph V} {a b c : V}
variable {A : Type w} [AddCommGroup A]

namespace Trees

/-- Forget the orientation of a dart. -/
def key (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩

@[simp] theorem key_symm (d : G.Dart) : key d.symm = key d :=
  Subtype.ext d.edge_symm

theorem key_eq {d e : G.Dart} (h : key d = key e) : d = e ∨ d = e.symm :=
  (dart_edge_eq_iff d e).mp (congrArg Subtype.val h)

variable {X : Type u}

/-- Every nonempty unoriented subset of these edges has a leaf. The source
map can denote either the initial vertex or the incident face. -/
def Forest (src : G.Dart → X) (S : Finset G.edgeSet) : Prop :=
  ∀ Q : G.Dart → Prop, (∀ d, Q d ↔ Q d.symm) → (∀ d, Q d → key d ∈ S) →
    (∃ d, Q d) → ∃ d, Q d ∧ ∀ e, Q e → src e = src d → e = d

/-- Connectivity on the designated vertex and edge sets by the cut criterion. -/
def Joined (src : G.Dart → X) (W : Finset X) (B : Finset G.edgeSet) : Prop :=
  ∀ Q : X → Prop, (∀ d, key d ∈ B → (Q (src d) ↔ Q (src d.symm))) →
    ∀ x ∈ W, ∀ y ∈ W, Q x ↔ Q y

private theorem Forest.step {src : G.Dart → X} {S : Finset G.edgeSet}
    (hs : Forest src S) {d : G.Dart} (fresh : ∀ e, key e ∈ S → src e ≠ src d.symm)
    (hne : src d ≠ src d.symm) : Forest src (insert (key d) S) := by
  intro Q hq hw he
  by_cases h : Q d
  · refine ⟨d.symm, (hq _).mp h, ?_⟩
    intro e he' hes
    rcases mem_insert.mp (hw e he') with hh | hh
    · exact (key_eq hh).elim (fun eq => (hne (eq ▸ hes)).elim) id
    · exact (fresh e hh hes).elim
  · refine hs Q hq (fun e he' => ?_) he
    rcases mem_insert.mp (hw e he') with hh | hh
    · rcases key_eq hh with rfl | rfl
      · contradiction
      · exact (h ((hq _).mpr he')).elim
    · exact hh

private theorem nextEdge {src : G.Dart → X} {W U : Finset X} {B : Finset G.edgeSet}
    (hj : Joined src W B) (hu : U ⊆ W) (hn : U.Nonempty) (hlt : U.card < W.card) :
    ∃ d, key d ∈ B ∧ src d ∈ U ∧ src d.symm ∉ U := by
  by_contra! h
  have closed (d : G.Dart) (hd : key d ∈ B) : src d ∈ U ↔ src d.symm ∈ U :=
    ⟨h d hd, fun he => by simpa using h d.symm (by simpa using hd) he⟩
  obtain ⟨x,hx⟩ := hn
  have hsub : W ⊆ U := fun y hy => (hj (· ∈ U) closed x (hu hx) y hy).mp hx
  exact hlt.not_ge (card_le_card hsub)

/-- Grow a tree one new vertex at a time. Labels on the selected edges
are integrated as soon as the new vertex is reached. -/
theorem spanning {src : G.Dart → X} {W : Finset X} {B : Finset G.edgeSet}
    (hj : Joined src W B) (hn : W.Nonempty) (ends : ∀ d, key d ∈ B → src d ∈ W)
    (f : G.Dart → A) (skew : ∀ d, f d.symm = -f d) :
    ∃ (S : Finset G.edgeSet) (g : X → A), S ⊆ B ∧ S.card + 1 = W.card ∧ Forest src S ∧
      ∀ d, key d ∈ S → f d = g (src d.symm) - g (src d) := by
  have grow (n : ℕ) (hlt : n < W.card) :
      ∃ (U : Finset X) (S : Finset G.edgeSet) (g : X → A),
        U ⊆ W ∧ U.card = n + 1 ∧ S ⊆ B ∧ S.card = n ∧ Forest src S ∧
        ∀ d, key d ∈ S → src d ∈ U ∧ f d = g (src d.symm) - g (src d) := by
    induction n with
    | zero =>
      obtain ⟨x,hx⟩ := hn
      refine ⟨{x}, ∅, fun _ => 0, singleton_subset_iff.mpr hx, card_singleton _,
        empty_subset _, card_empty, ?_, ?_⟩
      · rintro Q _ h ⟨d,hd⟩
        exact (notMem_empty _ (h d hd)).elim
      · simp
    | succ n ih =>
      obtain ⟨U,S,g,hu,cu,hs,cs,ht,hg⟩ := ih (by omega)
      obtain ⟨d,hd,ha,hb⟩ := nextEdge hj hu (card_pos.mp (by omega)) (by omega)
      have fresh (e : G.Dart) (he : key e ∈ S) : src e ≠ src d.symm :=
        ne_of_mem_of_not_mem (hg _ he).1 hb
      have hne : src d ≠ src d.symm := ne_of_mem_of_not_mem ha hb
      have newEdge : key d ∉ S := fun h => hb (hg d.symm (by simpa using h)).1
      let g' := Function.update g (src d.symm) (g (src d) + f d)
      have diff : f d = g' (src d.symm) - g' (src d) := by
        simp [g', Function.update_of_ne hne]
      refine ⟨insert (src d.symm) U, insert (key d) S, g',
        insert_subset (ends d.symm (by simpa using hd)) hu, ?_, insert_subset hd hs,
        ?_, ht.step fresh hne, ?_⟩
      · rw [card_insert_of_notMem hb, cu]
      · rw [card_insert_of_notMem newEdge, cs]
      · intro e he
        rcases mem_insert.mp he with eq | mem
        · rcases key_eq eq with rfl | rfl
          · exact ⟨mem_insert_of_mem ha, diff⟩
          · refine ⟨mem_insert_self _ _, ?_⟩
            rw [skew, diff, neg_sub, Dart.symm_symm]
        · have hr := fresh e.symm (by simpa using mem)
          exact ⟨mem_insert_of_mem (hg e mem).1, by
            rw [hg e mem |>.2]
            simp only [g', Function.update_of_ne (fresh e mem), Function.update_of_ne hr]⟩
  have pos := card_pos.mpr hn
  obtain ⟨_,S,g,_,_,hs,cs,ht,hg⟩ := grow (W.card-1) (by omega)
  exact ⟨S,g,hs,by omega,ht,fun d hd => (hg d hd).2⟩

end Trees

open Trees
variable (P : PackingData G a b c)

/-- Reformulation of connectedness of the dual on the actual face type. -/
theorem face_constant (Q : P.Face → Prop)
    (h : ∀ d, Q (P.face d) ↔ Q (P.face d.symm)) (x y : P.Face) : Q x ↔ Q y := by
  let R : V → V → Prop := fun i j => ∃ e : G.Adj i j, Q (P.face ⟨(i,j),e⟩)
  have rd (d : G.Dart) : R d.fst d.snd ↔ Q (P.face d) :=
    ⟨fun ⟨_, he⟩ => he, fun he => ⟨d.adj, he⟩⟩
  have swap (i j : V) : R i j → R j i := by
    rintro ⟨e, he⟩
    exact ⟨e.symm, (h ⟨(i,j),e⟩).mp he⟩
  have tri (i j k : V) (ht : P.t i j k) : R i j ↔ R j k := by
    let d : G.Dart := ⟨(i,j), P.edge _ _ _ ht⟩
    have he : (P.rot d).snd = k := P.third_eq d ht
    rw [← he]
    exact (rd d).trans ((by rw [P.face_rot] : Q (P.face d) ↔ Q (P.face (P.rot d))).trans
      (rd (P.rot d)).symm)
  obtain ⟨d,rfl⟩ := P.face_surjective x
  obtain ⟨e,rfl⟩ := P.face_surjective y
  exact (rd d).symm.trans ((P.dual R (fun i j => ⟨swap i j, swap j i⟩)
    tri _ _ _ _ d.adj e.adj).trans (rd e))

/-- A cut separating two faces can never have a unique dart out of a
vertex. The permutation reversing and rotating darts preserves the source,
so the sum of changes of the indicator there is zero. -/
theorem cut_no_leaf [Finite V] (Q : P.Face → Prop) (d : G.Dart)
    (hd : ¬ (Q (P.face d) ↔ Q (P.face d.symm))) :
    ∃ e : G.Dart, e.fst = d.fst ∧ e ≠ d ∧ ¬ (Q (P.face e) ↔ Q (P.face e.symm)) := by
  let := Fintype.ofFinite V
  let turn : Equiv.Perm G.Dart :=
    (show Equiv.Perm G.Dart from ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩).trans P.rot
  let z : G.Dart → ℤ := fun e => if e.fst = d.fst ∧ Q (P.face e) then 1 else 0
  have zturn (e : G.Dart) :
      z (turn e) = if e.fst = d.fst ∧ Q (P.face e.symm) then 1 else 0 := by
    change z (P.rot e.symm) = _
    simp only [z, rot_fst, show e.symm.snd = e.fst from rfl, face_rot]
  have hz : ∑ e, (z (turn e) - z e) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp turn z, sub_self]
  by_contra! h
  rw [sum_eq_single d, sub_eq_zero, zturn] at hz
  · by_cases h₁ : Q (P.face d) <;> by_cases h₂ : Q (P.face d.symm) <;>
      simp [h₁,h₂,z] at hd hz
  · intro e _ he
    rw [sub_eq_zero, zturn]
    by_cases hx : e.fst = d.fst
    · simp only [z, h e hx he]
    · simp [z,hx]
  · simp

/-- Removing any primal forest preserves connectivity of the dual. -/
theorem dual_complement [Finite V] {S : Finset G.edgeSet}
    (hs : Forest (fun d : G.Dart => d.fst) S) (Q : P.Face → Prop)
    (h : ∀ d, key d ∉ S → (Q (P.face d) ↔ Q (P.face d.symm))) :
    ∀ x y, Q x ↔ Q y := by
  apply P.face_constant
  let cut (d : G.Dart) := ¬ (Q (P.face d) ↔ Q (P.face d.symm))
  have flip (d : G.Dart) : cut d ↔ cut d.symm := by
    simp only [cut, Dart.symm_symm, iff_comm]
  have supp (d : G.Dart) (hd : cut d) : key d ∈ S := by
    by_contra hn
    exact hd (h d hn)
  intro d
  by_contra hd
  obtain ⟨e,he,leaf⟩ := hs cut flip supp ⟨d,hd⟩
  obtain ⟨k,hk,hne,hcut⟩ := P.cut_no_leaf Q e he
  exact hne (leaf k hcut hk)

private theorem residual_zero {S : Finset G.edgeSet}
    (ht : Forest P.face S) (r : G.Dart → A) (skew : ∀ d, r d.symm = -r d)
    (closed : ∀ d, r d + r (P.rot d) + r (P.rot (P.rot d)) = 0)
    (supp : ∀ d, r d ≠ 0 → key d ∈ S) (d : G.Dart) : r d = 0 := by
  by_contra hd
  obtain ⟨e,he,leaf⟩ := ht (fun e => r e ≠ 0) (fun _ => by simp [skew]) supp ⟨d,hd⟩
  have h₁ : r (P.rot e) = 0 := by
    by_contra h
    exact P.rot_ne e (leaf _ h (P.face_rot _))
  have h₂ : r (P.rot (P.rot e)) = 0 := by
    by_contra h
    exact P.rot_two_ne e (leaf _ h (by simp))
  exact he (by simpa only [h₁,h₂,add_zero] using closed e)

private theorem primalJoined [Fintype V] [Fintype G.edgeSet] (h : G.Connected) :
    Joined (fun d : G.Dart => d.fst) univ univ := by
  intro Q hQ x _ y _
  have reach := (reachable_iff_reflTransGen _ _).mp (h x y)
  induction reach with
  | refl => rfl
  | tail _ hxy ih => exact (ih (mem_univ _)).trans (hQ ⟨(_, _),hxy⟩ (mem_univ _))

/-- Any closed, skew-symmetric additive labeling on the oriented edges
of the sphere comes from vertex potentials. No division or torsion-freeness
is needed, so the same proof works for angles modulo a full turn. -/
theorem exactPotential [Finite V] (f : G.Dart → A) (skew : ∀ d, f d.symm = -f d)
    (closed : ∀ d, f d + f (P.rot d) + f (P.rot (P.rot d)) = 0) :
    ∃ g : V → A, ∀ d : G.Dart, f d = g d.snd - g d.fst := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite P.Face
  obtain ⟨S,g,_,hc,ht,hg⟩ := spanning (primalJoined P.connected) ⟨a,mem_univ _⟩
    (fun _ _ => mem_univ _) f skew
  have dual : Joined P.face univ Sᶜ := by
    intro Q hQ x _ y _
    exact P.dual_complement ht Q (fun d hd => hQ d (mem_compl.mpr hd)) x y
  let d₀ : G.Dart := ⟨(a,b), P.edge _ _ _ P.outer⟩
  obtain ⟨T,_,hsub,hcard,hforest,_⟩ := spanning dual ⟨P.face d₀,mem_univ _⟩
    (fun _ _ => mem_univ _) (fun _ => (0 : ℤ)) (fun _ => (neg_zero).symm)
  have eq : T = Sᶜ := by
    apply eq_of_subset_of_card_le hsub
    rw [card_compl]
    rw [card_univ, ← Nat.card_eq_fintype_card] at hc hcard
    rw [← Nat.card_eq_fintype_card]
    have := P.eulerFaces
    omega
  let r (d : G.Dart) := f d - (g d.snd - g d.fst)
  have rs (d : G.Dart) : r d.symm = -r d := by
    change f d.symm - (g d.fst - g d.snd) = -(f d - (g d.snd - g d.fst))
    rw [skew, ← neg_sub (g d.snd) (g d.fst), neg_sub_neg, neg_sub]
  have rc (d : G.Dart) : r d + r (P.rot d) + r (P.rot (P.rot d)) = 0 := by
    simp only [r, sub_add_sub_comm, closed, rot_fst, rot_two_snd]
    rw [add_comm _ (g d.fst), ← add_assoc, sub_self, sub_self]
  have support (d : G.Dart) (hr : r d ≠ 0) : key d ∈ T := by
    rw [eq, mem_compl]
    exact fun hd => hr (sub_eq_zero.mpr (hg d hd))
  exact ⟨g, fun d => sub_eq_zero.mp (P.residual_zero hforest r rs rc support d)⟩

end
end PlanarHost.PackingData
