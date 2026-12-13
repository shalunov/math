module

public import CarveCore

@[expose] public section

/-! For a subcubic pattern H, a branch model with distinct crossing edges is an
edge-disjoint routing: use a tripod inside each connected branch. -/
noncomputable section
namespace Carve.Graph
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Graph V E} {s : Finset V}

theorem contains_vertex (h : G.Bond s) : s.Nonempty := by
  induction h with
  | leaf => exact singleton_nonempty _
  | join _ _ _ _ ih _ => exact ih.mono subset_union_left

theorem fan_index {I : Type} [Fintype I] (count : Fintype.card I ≤ 3) (h : G.Bond s)
    (f : I → V) (mem : ∀ i, f i ∈ s) :
    ∃ v ∈ s, ∃ W : I → Finset E, (∀ i, G.Leg s v (f i) (W i)) ∧
      ∀ i j, i ≠ j → Disjoint (W i) (W j) := by
  obtain ⟨u,hu⟩ := contains_vertex h
  let e : I ↪ Fin 3 := ⟨fun i => Fin.castLE count (Fintype.equivFin I i),by
    intro i j he
    apply (Fintype.equivFin I).injective
    exact Fin.ext (congrArg (@Fin.val 3) he)⟩
  let a := Function.extend e f (fun _ => u)
  have ha (i : Fin 3) : a i ∈ s := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [show a = Function.extend e f (fun _ => u) from rfl, e.injective.extend_apply]
      exact mem _
    · unfold a; rw [Function.extend_apply' _ _ _ hi]; exact hu
  obtain ⟨v,hv,X,Y,Z,hX,hY,hZ,xy,xz,yz⟩ :=
    bond_fans h _ (ha 0) _ (ha 1) _ (ha 2)
  let w := ![X,Y,Z]
  have hw (i : Fin 3) : G.Leg s v (a i) (w i) := by
    fin_cases i <;> first | exact hX | exact hY | exact hZ
  have sep (i j : Fin 3) (ne : i ≠ j) : Disjoint (w i) (w j) := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact xy | exact xz | exact yz | exact xy.symm | exact xz.symm | exact yz.symm
  refine ⟨v,hv,fun i => w (e i),fun i => ?_,fun i j ne => sep _ _ (e.injective.ne ne)⟩
  have := hw (e i)
  unfold a at this
  rw [e.injective.extend_apply] at this
  exact this

variable {U J : Type} [DecidableEq U] [DecidableEq J] [Fintype J] {H : Graph U J}

def spans (H : Graph U J) (B : U → Finset V) (G : Graph V E) (c : J → E) (x y : J → V) :=
  ∀ j, x j ∈ B (H.src j) ∧ y j ∈ B (H.dst j) ∧
    ((G.src (c j) = x j ∧ G.dst (c j) = y j) ∨
     (G.src (c j) = y j ∧ G.dst (c j) = x j))

lemma distinct_blocks {B : U → Finset V} (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {i j : U} {v : V} (hi : v ∈ B i) (hj : v ∈ B j) : i = j := by
  by_contra h; exact disjoint_left.mp (hd i j h) hi hj

lemma exclude_edge {B : U → Finset V} (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {c : J → E} {x y : J → V} (h : spans H B G c x y) (j : J) (i : U) :
    c j ∉ G.inner (B i) := by
  intro hi
  obtain ⟨a,b⟩ := (G.mem_inner _ _).mp hi
  obtain ⟨hx,hy,d⟩ := h j
  have hx' : x j ∈ B i := by grind
  have hy' : y j ∈ B i := by grind
  exact H.sep j ((distinct_blocks hd hx hx').trans (distinct_blocks hd hy' hy))

lemma cross_injective {B : U → Finset V} (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hs : H.Simple) {c : J → E} {x y : J → V} (h : spans H B G c x y) :
    Function.Injective c := by
  intro i j he
  obtain ⟨hx,hy,hi⟩ := h i
  obtain ⟨hu,hv,hj⟩ := h j
  have hr : (x i = x j ∧ y i = y j) ∨ (x i = y j ∧ y i = x j) := by grind
  apply hs
  rcases hr with ⟨r,s⟩|⟨r,s⟩
  · rw [r] at hx; rw [s] at hy
    exact Or.inl ⟨distinct_blocks hd hx hu,distinct_blocks hd hy hv⟩
  · rw [r] at hx; rw [s] at hy
    exact Or.inr ⟨distinct_blocks hd hx hv,distinct_blocks hd hy hu⟩

lemma source_rim (H : Graph U J) (i : J) : i ∈ H.rim {H.src i} := by
  simp [Ne.symm (H.sep i)]

lemma target_rim (H : Graph U J) (i : J) : i ∈ H.rim {H.dst i} := by
  simp [H.sep i]

theorem route_minor (hH : H.Subcubic) (B : U → Finset V) (hb : ∀ i, G.Bond (B i))
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {c : J → E} {x y : J → V} (h : spans H B G c x y) (inj : Function.Injective c) :
    Nonempty (G.Route H) := by
  classical
  let port (u : U) (j : ↥(H.rim {u})) := if H.src j = u then x j else y j
  have mem (u : U) (j : ↥(H.rim {u})) : port u j ∈ B u := by
    have hj := j.2
    rw [mem_rim] at hj
    simp only [mem_singleton] at hj
    obtain ⟨hx,hy,_⟩ := h j
    unfold port
    split <;> grind
  have count (i : U) : Fintype.card ↥(H.rim {i}) ≤ 3 := by
    rw [Fintype.card_coe]; exact hH i
  choose p hp W hw dis using fun i => fan_index (count i) (hb i) (port i) (mem i)
  let P : U ↪ V := ⟨p,fun i j he =>
    distinct_blocks hd (hp i) (show p i ∈ B j by rw [he]; exact hp j)⟩
  have ds (i j : U) (a : ↥(H.rim {i})) (b : ↥(H.rim {j})) (ne : a.val ≠ b.val) :
      Disjoint (W i a) (W j b) := by
    by_cases ij : i = j
    · subst j
      exact dis i a b (fun e => ne (by rw [e]))
    · exact (G.disj_inner_hit (hd i j ij)).mono (hw i a).1
        ((hw j b).1.trans (G.inner_subset_hit _))
  have avoids (i : U) (a : ↥(H.rim {i})) (j : J) : c j ∉ W i a :=
    fun ha => exclude_edge hd h j i ((hw i a).1 ha)
  let s (i : J) : ↥(H.rim {H.src i}) := ⟨i, H.source_rim i⟩
  let t (i : J) : ↥(H.rim {H.dst i}) := ⟨i, H.target_rim i⟩
  let C (i : J) := (W (H.src i) (s i) ∪ {c i}) ∪ W (H.dst i) (t i)
  refine routable P C (fun i => ?_) (fun i j ne => ?_)
  · have a := (hw (H.src i) (s i)).2
    have b := (hw (H.dst i) (t i)).2
    have hs : port (H.src i) (s i) = x i := by simp [port,s]
    have ht : port (H.dst i) (t i) = y i := by simp [port,t,H.sep i]
    rw [hs] at a; rw [ht] at b
    exact (a.join (edge_case (h i).2.2)).join b.flip
  · simp only [C,disjoint_union_left,disjoint_union_right,disjoint_singleton_left,
      disjoint_singleton_right,mem_union,mem_singleton,not_or]
    repeat' first | constructor | exact ds _ _ _ _ ne | exact avoids _ _ _ | exact inj.ne ne | exact inj.ne (Ne.symm ne)

theorem tetra_route {B : Fin 4 → Finset V} (hb : ∀ i, G.Bond (B i))
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ht : ∀ i j, i ≠ j → G.Touch (B i) (B j)) : Nonempty (G.Route K4.graph) := by
  choose c x y h using fun i => touch_edge (ht _ _ (K4.graph.sep i))
  have hh : spans K4.graph B G c x y := h
  have hc : K4.graph.Subcubic := by unfold Subcubic; decide
  exact route_minor hc B hb hd hh (cross_injective hd K4.simple hh)

end Carve.Graph
end

/-! Finite loopless multigraphs: obstructing a width-three carving. -/
noncomputable section
namespace Carve.Graph
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)

set_option linter.unusedSectionVars false
private def Blocks (P : Finset (Finset V)) : Prop :=
  (∀ s ∈ P, G.Bond s) ∧ (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t)

variable {G} {P Q : Finset (Finset V)} {s t u v x y z w A : Finset V}

private theorem bond_ne (h : G.Bond s) : s.Nonempty := by
  induction h with
  | leaf a => exact singleton_nonempty _
  | join _ _ _ _ h _ => exact h.mono subset_union_left

private theorem touch_sym (h : G.Touch s t) : G.Touch t s := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.symm⟩

private theorem touch_mono (h : G.Touch s t) (h' : t ⊆ u) : G.Touch s u := by
  obtain ⟨e,he⟩ := h
  exact ⟨e, he.imp (fun a => ⟨a.1, h' a.2⟩) (fun a => ⟨h' a.1,a.2⟩)⟩

private def fuse (P : Finset (Finset V)) (x y : Finset V) :=
  insert (x ∪ y) ((P.erase x).erase y)

private theorem mem_fuse : s ∈ fuse P x y ↔ s = x ∪ y ∨ (s ∈ P ∧ s ≠ x ∧ s ≠ y) := by
  simp only [fuse, mem_insert, mem_erase]
  tauto

private theorem fuse_small (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    #(fuse P x y) < #P := by
  have h₁ := card_erase_lt_of_mem hx
  have h₂ := card_erase_lt_of_mem (mem_erase.mpr ⟨hxy.symm,hy⟩ : y ∈ P.erase x)
  exact lt_of_le_of_lt (card_insert_le _ _) (by omega)

private theorem fuse_new (hp : G.Blocks P) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    x ∪ y ∉ P := by
  intro h
  have he : ∀ t ∈ P, t ⊆ x ∪ y → t = x ∪ y := by
    intro t ht hsub
    by_contra hn
    obtain ⟨a,ha⟩ := bond_ne (hp.1 _ ht)
    exact disjoint_left.mp (hp.2 _ ht _ h hn) ha (hsub ha)
  exact hxy ((he _ hx subset_union_left).trans (he _ hy subset_union_right).symm)

private theorem blocks_fuse (hp : G.Blocks P) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    (ht : G.Touch x y) : G.Blocks (fuse P x y) := by
  constructor
  · intro s hs
    rcases mem_fuse.mp hs with rfl|hs
    · exact .join (hp.2 _ hx _ hy hxy) (hp.1 _ hx) (hp.1 _ hy) ht
    · exact hp.1 _ hs.1
  · intro s hs t ht hst
    rcases mem_fuse.mp hs with rfl|⟨hs,hsx,hsy⟩ <;>
      rcases mem_fuse.mp ht with rfl|⟨ht,htx,hty⟩
    · exact (hst rfl).elim
    · exact disjoint_union_left.mpr ⟨hp.2 _ hx _ ht htx.symm, hp.2 _ hy _ ht hty.symm⟩
    · exact disjoint_union_right.mpr ⟨hp.2 _ hs _ hx hsx, hp.2 _ hs _ hy hsy⟩
    · exact hp.2 _ hs _ ht hst

variable (G)

open Classical in
private def nbr (P : Finset (Finset V)) (x : Finset V) :=
  P.filter fun y => y ≠ x ∧ G.Touch x y

variable {G}

private theorem mem_nbr : s ∈ G.nbr P t ↔ s ∈ P ∧ s ≠ t ∧ G.Touch t s := by
  classical
  simp only [nbr, mem_filter]

private theorem nbr_sub : G.nbr P t ⊆ P.erase t := by
  intro a ha
  exact mem_erase.mpr ⟨(mem_nbr.mp ha).2.1, (mem_nbr.mp ha).1⟩

private theorem nbr_shrink (hs : G.nbr P t ⊆ Q) : G.nbr P t ⊆ G.nbr Q t := by
  intro a ha
  exact mem_nbr.mpr ⟨hs ha,(mem_nbr.mp ha).2⟩

private theorem min_family [Fintype V] (R : Finset (Finset V) → Prop)
    (hr : ∃ P, R P) : ∃ P, R P ∧ ∀ Q, R Q → #P ≤ #Q := by
  classical
  obtain ⟨P,hP⟩ := hr
  obtain ⟨Q,hQ,hmin⟩ := exists_min_image (univ.filter R) Finset.card
    ⟨P,mem_filter.mpr ⟨mem_univ _,hP⟩⟩
  exact ⟨Q,(mem_filter.mp hQ).2, fun X hX => hmin X (mem_filter.mpr ⟨mem_univ _,hX⟩)⟩

/- First minimisation. In a partition into the fewest carvable connected
   blocks, every block which has a neighbour has three distinct neighbours. -/
private theorem null_blocks (hP : G.Blocks P) (hc : ∀ x ∈ P, G.Carved 3 x)
    (hzero : ∀ x ∈ P, G.rim x = ∅) :
    G.Carved 3 (P.biUnion id) ∧ G.rim (P.biUnion id) = ∅ := by
  induction P using Finset.induction_on with
  | empty => simp [Carved.empty, rim]
  | @insert x P hx ih =>
    have hP' : G.Blocks P :=
      ⟨fun s hs => hP.1 s (mem_insert_of_mem hs),fun s hs t ht =>
        hP.2 s (mem_insert_of_mem hs) t (mem_insert_of_mem ht)⟩
    have hd : Disjoint x (P.biUnion id) := by
      apply (disjoint_biUnion_right _ _ _).mpr
      intro y hy
      exact hP.2 x (mem_insert_self _ _) y (mem_insert_of_mem hy) (by rintro rfl; contradiction)
    obtain ⟨hs,hr⟩ := ih hP' (fun a ha => hc _ (mem_insert_of_mem ha))
      (fun a ha => hzero _ (mem_insert_of_mem ha))
    rw [biUnion_insert, id_eq]
    have hf : G.rim (x ∪ P.biUnion id) = ∅ := by
      simp [G.rim_merge hd, hr, hzero x (mem_insert_self _ _)]
    exact ⟨.join hd (hc _ (mem_insert_self _ _)) hs (by simp [hf]), hf⟩

private theorem rim_touch (hd : Disjoint s t) :
    G.Touch s t ↔ (G.rim s ∩ G.rim t).Nonempty := by
  simp only [Touch, Finset.Nonempty, mem_inter, mem_rim, Finset.disjoint_left] at *
  apply exists_congr
  intros
  grind

private theorem min_degree [Fintype V] (hs : G.Subcubic) (hc : ¬ G.Carved 3 univ) :
    ∃ Q, G.Blocks Q ∧ Q.Nonempty ∧ ∀ s ∈ Q, 3 ≤ #(G.nbr Q s) := by
  let R := fun P : Finset (Finset V) =>
    G.Blocks P ∧ (∀ x ∈ P, G.Carved 3 x) ∧ ∀ v : V, ∃ x ∈ P, v ∈ x
  have hR : ∃ P, R P := by
    refine ⟨univ.image (fun x : V => ({x} : Finset V)), ⟨?_,?_⟩,?_,?_⟩
    · simp only [mem_image, mem_univ, true_and]
      rintro _ ⟨x,rfl⟩
      exact .leaf _
    · simp only [mem_image, mem_univ, true_and]
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
      simpa using h
    · simp only [mem_image, mem_univ, true_and]
      rintro _ ⟨x,rfl⟩
      exact .leaf _ (hs x)
    · intro v
      exact ⟨{v},mem_image.mpr ⟨v,mem_univ _,rfl⟩,mem_singleton_self _⟩
  obtain ⟨P,⟨hP,hcP,hcover⟩,hmin⟩ := min_family R hR
  have edge : ∀ s ∈ P, ∀ t ∈ P, s ≠ t → G.Touch s t →
      #(G.rim s) = 3 ∧ #(G.rim s ∩ G.rim t) = 1 := by
    intro s hs t ht hst h
    have hd := hP.2 _ hs _ ht hst
    have hlarge : ¬ #(G.rim (s ∪ t)) ≤ 3 := by
      intro hle
      apply (fuse_small hs ht hst).not_ge
      apply hmin
      refine ⟨blocks_fuse hP hs ht hst h,?_,?_⟩
      · intro a ha
        rcases mem_fuse.mp ha with rfl|ha
        · exact .join hd (hcP _ hs) (hcP _ ht) hle
        · exact hcP _ ha.1
      · intro v
        obtain ⟨a,ha,hv⟩ := hcover v
        by_cases h₁ : a = s
        · subst a
          exact ⟨s ∪ t,mem_fuse.mpr (.inl rfl),mem_union_left _ hv⟩
        by_cases h₂ : a = t
        · subst a
          exact ⟨s ∪ t,mem_fuse.mpr (.inl rfl),mem_union_right _ hv⟩
        exact ⟨a,mem_fuse.mpr (.inr ⟨ha,h₁,h₂⟩),hv⟩
    have h₁ := G.width (hcP _ hs)
    have h₂ := G.width (hcP _ ht)
    have h₃ := card_pos.mpr ((rim_touch hd).mp h)
    have h₄ := card_sdiff_add_card_inter (G.rim s) (G.rim t)
    have h₅ := card_sdiff_add_card_inter (G.rim t) (G.rim s)
    rw [inter_comm] at h₅
    rw [G.rim_merge hd] at hlarge
    have h₆ := card_union_le (G.rim s \ G.rim t) (G.rim t \ G.rim s)
    omega
  let Q := P.filter fun x => (G.rim x).Nonempty
  have hsub : Q ⊆ P := filter_subset _ _
  refine ⟨Q, ⟨fun a ha => hP.1 _ (hsub ha),fun a ha b hb =>
    hP.2 _ (hsub ha) _ (hsub hb)⟩,?_,?_⟩
  · by_contra hno
    have hz : ∀ x ∈ P, G.rim x = ∅ := by
      intro x hx
      by_contra h
      exact hno ⟨x,mem_filter.mpr ⟨hx,nonempty_iff_ne_empty.mpr h⟩⟩
    have hh := (null_blocks hP hcP hz).1
    have he : P.biUnion id = univ := by
      ext v
      simp only [mem_biUnion,id_eq,mem_univ,iff_true]
      exact hcover v
    exact hc (he ▸ hh)
  · intro s hs
    obtain ⟨hsP,hs'⟩ := mem_filter.mp hs
    have each : ∀ e ∈ G.rim s, ∃ t ∈ G.nbr Q s, e ∈ G.rim t := by
      intro e he
      obtain ⟨t,ht,hst,het⟩ : ∃ t ∈ P, s ≠ t ∧ e ∈ G.rim t := by
        rcases (G.mem_rim s e).mp he with ⟨hl,hr⟩|⟨hl,hr⟩
        · obtain ⟨t,ht,hd⟩ := hcover (G.dst e)
          have hn : s ≠ t := by rintro rfl; contradiction
          exact ⟨t,ht,hn,(G.mem_rim t e).mpr (.inr
            ⟨disjoint_left.mp (hP.2 _ hsP _ ht hn) hl,hd⟩)⟩
        · obtain ⟨t,ht,hd⟩ := hcover (G.src e)
          have hn : s ≠ t := by rintro rfl; contradiction
          exact ⟨t,ht,hn,(G.mem_rim t e).mpr (.inl
            ⟨hd,disjoint_left.mp (hP.2 _ hsP _ ht hn) hr⟩)⟩
      exact ⟨t,mem_nbr.mpr ⟨mem_filter.mpr ⟨ht,e,het⟩,hst.symm,
        (rim_touch (hP.2 _ hsP _ ht hst)).mpr ⟨e,mem_inter.mpr ⟨he,het⟩⟩⟩,het⟩
    obtain ⟨i,hi⟩ := hs'
    obtain ⟨t,ht,_⟩ := each i hi
    obtain ⟨ht',hnt,htt⟩ := mem_nbr.mp ht
    rw [← (edge _ hsP _ (hsub ht') hnt.symm htt).1]
    let f := fun t => G.rim s ∩ G.rim t
    have hh : G.rim s ⊆ (G.nbr Q s).biUnion f := by
      intro e he
      obtain ⟨t,ht,het⟩ := each e he
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨he,het⟩⟩
    refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
    have hsum : ∀ u ∈ G.nbr Q s, #(f u) = 1 := by
      intro u hu
      obtain ⟨hu',hnu,htu⟩ := mem_nbr.mp hu
      exact (edge _ hsP _ (hsub hu') hnu.symm htu).2
    rw [sum_congr rfl hsum]
    simp

/- When a contraction spoils the degree of a surviving block, that block
   had degree three and was adjacent to both ends. -/
private theorem loss (hp : G.Blocks P) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    (hs : s ∈ P) (hn : #(G.nbr (fuse P x y) s) < #(G.nbr P s)) :
    #(G.nbr P s) ≤ #(G.nbr (fuse P x y) s) + 1 ∧ G.Touch s x ∧ G.Touch s y := by
  have hott : G.Touch s x ∨ G.Touch s y := by
    by_contra h
    apply hn.not_ge
    refine card_le_card (nbr_shrink ?_)
    intro a ha
    obtain ⟨haP,_,hta⟩ := mem_nbr.mp ha
    exact mem_fuse.mpr (.inr ⟨haP,fun he => h (.inl (he ▸ hta)),
      fun he => h (.inr (he ▸ hta))⟩)
  have hnew := fuse_new hp hx hy hxy
  have hjoin : x ∪ y ∈ G.nbr (fuse P x y) s := by
    refine mem_nbr.mpr ⟨mem_fuse.mpr (.inl rfl),fun he => hnew (he.symm ▸ hs),?_⟩
    exact hott.elim (fun h => touch_mono h subset_union_left)
      (fun h => touch_mono h subset_union_right)
  let T := (G.nbr (fuse P x y) s).erase (x ∪ y)
  have hsmall : #T < #(G.nbr (fuse P x y) s) := by
    exact card_erase_lt_of_mem hjoin
  have hsub : G.nbr P s ⊆ insert x (insert y T) := by
    intro a ha
    obtain ⟨haP,hne,hta⟩ := mem_nbr.mp ha
    by_cases hax : a = x
    · exact mem_insert.mpr (.inl hax)
    by_cases hay : a = y
    · exact mem_insert_of_mem (mem_insert.mpr (.inl hay))
    refine mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨?_,?_⟩))
    · exact fun he => hnew (he ▸ haP)
    · exact mem_nbr.mpr ⟨mem_fuse.mpr (.inr ⟨haP,hax,hay⟩),hne,hta⟩
  have he := eq_of_subset_of_card_le hsub
    (by have := card_insert_le x (insert y T); have := card_insert_le y T; omega)
  have ht : x ∈ G.nbr P s := by rw [he]; simp
  have hu : y ∈ G.nbr P s := by rw [he]; simp
  refine ⟨?_,(mem_nbr.mp ht).2.2,(mem_nbr.mp hu).2.2⟩
  have := card_le_card hsub
  have := card_insert_le x (insert y T)
  have := card_insert_le y T
  omega

private theorem spoiled (hp : G.Blocks P) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    (hs : s ∈ P) (ho : 3 ≤ #(G.nbr P s)) (hn : #(G.nbr (fuse P x y) s) < 3) :
    #(G.nbr P s) = 3 ∧ G.Touch s x ∧ G.Touch s y := by
  obtain ⟨h,h'⟩ := loss hp hx hy hxy hs (hn.trans_le ho)
  exact ⟨by omega,h'⟩

private theorem outside_pair (h : 3 ≤ #P) (u v : Finset V) :
    ∃ t ∈ P, t ≠ u ∧ t ≠ v := by
  obtain ⟨t,ht,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show #({u,v} : Finset (Finset V)) < #P by
      have h₁ := card_insert_le u ({v} : Finset (Finset V))
      rw [card_singleton] at h₁
      omega)
  exact ⟨t,ht,by simpa using hn⟩

private theorem triple_card (hu : u ≠ v) (hv : u ≠ w) (hw : v ≠ w) :
    #({u,v,w} : Finset (Finset V)) = 3 := by
  rw [card_insert_of_notMem (by simp [hu,hv]),card_pair hw]

private theorem precisely (ht : #(G.nbr P t) = 3) (hu : u ≠ v) (hv : u ≠ w) (hw : v ≠ w)
    (h₁ : u ∈ G.nbr P t) (h₂ : v ∈ G.nbr P t) (h₃ : w ∈ G.nbr P t) :
    G.nbr P t = {u,v,w} := by
  symm
  apply eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  · rw [triple_card hu hv hw,ht]

private theorem fused_nbr (hp : G.Blocks P) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    (hs : s ∈ P) (hsx : s ≠ x) (hsy : s ≠ y) (ht : G.Touch x s ∨ G.Touch y s) :
    s ∈ G.nbr (fuse P x y) (x ∪ y) :=
  mem_nbr.mpr ⟨mem_fuse.mpr (.inr ⟨hs,hsx,hsy⟩),fun he => fuse_new hp hx hy hxy (he ▸ hs),
    touch_sym (ht.elim (fun h => touch_mono (touch_sym h) subset_union_left)
      (fun h => touch_mono (touch_sym h) subset_union_right))⟩

private theorem three_nbr (hu : u ≠ v) (hv : u ≠ w) (hw : v ≠ w)
    (h₁ : u ∈ P) (h₂ : v ∈ P) (h₃ : w ∈ P) :
    3 ≤ #P := by
  rw [← triple_card hu hv hw]
  apply card_le_card
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl <;> assumption

/- For the second minimisation, the root alone may have degree < 3. -/
private def Rooted (G : Graph V E) (P : Finset (Finset V)) : Prop :=
  G.Blocks P ∧ 2 ≤ #P ∧ ∃ A ∈ P, ∀ x ∈ P, x ≠ A → 3 ≤ #(G.nbr P x)

private theorem rooting [Fintype V] (hs : G.Subcubic) (hc : ¬ G.Carved 3 univ) :
    ∃ P A, G.Blocks P ∧ 4 ≤ #P ∧ A ∈ P ∧ (G.nbr P A).Nonempty ∧
      (∀ t ∈ P, t ≠ A → 3 ≤ #(G.nbr P t)) ∧
      ∀ Q, #Q < #P → G.Blocks Q → 2 ≤ #Q → ∀ B ∈ Q,
        ∃ t ∈ Q, t ≠ B ∧ #(G.nbr Q t) < 3 := by
  obtain ⟨Q,hQ,⟨a,ha⟩,hq⟩ := min_degree hs hc
  have hcard : 4 ≤ #Q := by
    have := (hq a ha).trans (card_le_card nbr_sub)
    have := card_erase_lt_of_mem ha
    omega
  obtain ⟨P,⟨hp,hcP,A,hA,deg⟩,hmin⟩ :=
    min_family G.Rooted ⟨Q,hQ,by omega,a,ha,fun x hx _ => hq x hx⟩
  obtain ⟨x,hx,hxA⟩ := exists_mem_notMem_of_card_lt_card
    (show #({A} : Finset (Finset V)) < #P by rw [card_singleton]; omega)
  have hfour : 4 ≤ #P := by
    have := (deg x hx (by simpa using hxA)).trans (card_le_card nbr_sub)
    have := card_erase_lt_of_mem hx
    omega
  refine ⟨P,A,hp,hfour,hA,?_,deg,?_⟩
  · by_contra h
    apply (card_erase_lt_of_mem hA).not_ge
    apply hmin
    refine ⟨⟨fun t ht => hp.1 _ (mem_of_mem_erase ht), fun t ht u hu =>
      hp.2 _ (mem_of_mem_erase ht) _ (mem_of_mem_erase hu)⟩,?_,x,?_,?_⟩
    · rw [card_erase_of_mem hA]; omega
    · exact mem_erase.mpr ⟨by simpa using hxA,hx⟩
    · intro t ht _
      obtain ⟨htA,htP⟩ := mem_erase.mp ht
      refine (deg _ htP htA).trans (card_le_card (nbr_shrink ?_))
      intro b hb
      obtain ⟨hbP,hbt,htb⟩ := mem_nbr.mp hb
      refine mem_erase.mpr ⟨?_,hbP⟩
      rintro rfl
      exact h ⟨_,mem_nbr.mpr ⟨htP,htA,touch_sym htb⟩⟩
  · intro S hs hp hc B hB
    by_contra! hh
    exact hs.not_ge (hmin S ⟨hp,hc,B,hB,hh⟩)

private theorem fuse_card (hp : G.Blocks P) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    #(fuse P x y) + 1 = #P := by
  have hd : x ∪ y ∉ (P.erase x).erase y :=
    fun h => fuse_new hp hx hy hxy (mem_of_mem_erase (mem_of_mem_erase h))
  have h' : y ∈ P.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
  have := card_erase_lt_of_mem h'
  have := card_erase_lt_of_mem hx
  unfold fuse
  rw [card_insert_of_notMem hd, card_erase_of_mem h', card_erase_of_mem hx]
  omega

private theorem common (hp : G.Blocks P) (hfour : 4 ≤ #P) (hA : A ∈ P)
    (deg : ∀ t ∈ P, t ≠ A → 3 ≤ #(G.nbr P t))
    (bad : ∀ Q, #Q < #P → G.Blocks Q → 2 ≤ #Q → ∀ B ∈ Q,
      ∃ t ∈ Q, t ≠ B ∧ #(G.nbr Q t) < 3)
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (ht : G.Touch x y)
    (hs : x = A ∨ 3 ≤ #(G.nbr (fuse P x y) (x ∪ y))) (hya : y ≠ A) :
    ∃ t ∈ P, t ≠ A ∧ t ≠ x ∧ t ≠ y ∧
      #(G.nbr P t) = 3 ∧ G.Touch t x ∧ G.Touch t y := by
  have hcard := fuse_card hp hx hy hxy
  have hbad := bad _ (fuse_small hx hy hxy) (blocks_fuse hp hx hy hxy ht) (by omega)
  by_cases hxa : x = A
  · obtain ⟨t,ht,hne,hn⟩ := hbad _ (mem_fuse.mpr (.inl rfl))
    obtain ⟨htP,htx,hty⟩ := (mem_fuse.mp ht).resolve_left hne
    have hta := hxa ▸ htx
    exact ⟨t,htP,hta,htx,hty,spoiled hp hx hy hxy htP (deg _ htP hta) hn⟩
  · obtain ⟨t,ht,hta,hn⟩ := hbad _ (mem_fuse.mpr (.inr ⟨hA,Ne.symm hxa,Ne.symm hya⟩))
    rcases mem_fuse.mp ht with rfl|⟨htP,htx,hty⟩
    · exact (hn.not_ge (hs.resolve_left hxa)).elim
    · exact ⟨t,htP,hta,htx,hty,spoiled hp hx hy hxy htP (deg _ htP hta) hn⟩

private theorem twin_degree (hp : G.Blocks P) (hfour : 4 ≤ #P) (hA : A ∈ P)
    (deg : ∀ t ∈ P, t ≠ A → 3 ≤ #(G.nbr P t))
    (bad : ∀ Q, #Q < #P → G.Blocks Q → 2 ≤ #Q → ∀ B ∈ Q,
      ∃ t ∈ Q, t ≠ B ∧ #(G.nbr Q t) < 3)
    (hx : x ∈ P) (hy : y ∈ P) (hxa : x ≠ A) (hya : y ≠ A) (hyx : y ≠ x)
    (hax : G.Touch A x) (hay : G.Touch A y) (hn : ¬ G.Touch A z)
    (ex : G.nbr P x = {A,y,z}) (ey : G.nbr P y = {A,x,z}) :
    #(G.nbr P z) = 3 := by
  let B := A ∪ x
  let Q := fuse P A x
  have hB : B ∈ Q := mem_fuse.mpr (.inl rfl)
  have hyQ : y ∈ Q := mem_fuse.mpr (.inr ⟨hy,hya,hyx⟩)
  have hyB : B ≠ y := fun he => fuse_new hp hA hx hxa.symm (show B ∈ P from he.symm ▸ hy)
  have hq := blocks_fuse hp hA hx hxa.symm hax
  change G.Blocks Q at hq
  have hBy : G.Touch B y := touch_sym (touch_mono (touch_sym hay) subset_union_left)
  have hm := fuse_card hp hA hx hxa.symm
  have hm' := fuse_card hq hB hyQ hyB
  change #Q + 1 = #P at hm
  obtain ⟨t,ht,hne,hdeg⟩ := bad _ (by
    exact lt_trans (fuse_small hB hyQ hyB) (fuse_small hA hx hxa.symm))
      (blocks_fuse hq hB hyQ hyB hBy) (by omega) _ (mem_fuse.mpr (.inl rfl))
  obtain ⟨htQ,htB,hty⟩ := (mem_fuse.mp ht).resolve_left hne
  obtain ⟨htP,hta,htx⟩ := (mem_fuse.mp htQ).resolve_left htB
  have hdn : #(G.nbr P t) ≤ #(G.nbr Q t) := by
    by_contra! hd
    obtain ⟨_,htA,htX⟩ := loss hp hA hx hxa.symm htP hd
    have hmem := mem_nbr.mpr ⟨htP,htx,touch_sym htX⟩
    rw [ex] at hmem
    have htz : t = z := by simpa [hta,hty] using hmem
    exact hn (htz ▸ touch_sym htA)
  have hd := deg t htP hta
  obtain ⟨hr,_,htY⟩ := spoiled hq hB hyQ hyB htQ (hd.trans hdn) hdeg
  have hmem := mem_nbr.mpr ⟨htP,hty,touch_sym htY⟩
  rw [ey] at hmem
  have htz : t = z := by simpa [hta,htx] using hmem
  rw [← htz]
  omega

private theorem twin_clique (hp : G.Blocks P) (hfour : 4 ≤ #P) (hA : A ∈ P)
    (deg : ∀ t ∈ P, t ≠ A → 3 ≤ #(G.nbr P t))
    (bad : ∀ Q, #Q < #P → G.Blocks Q → 2 ≤ #Q → ∀ B ∈ Q,
      ∃ t ∈ Q, t ≠ B ∧ #(G.nbr Q t) < 3)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hxa : x ≠ A) (hya : y ≠ A) (hyx : y ≠ x)
    (hza : z ≠ A) (hzx : z ≠ x) (hzy : z ≠ y)
    (hax : G.Touch A x) (hay : G.Touch A y)
    (hxz : G.Touch x z) (hyz : G.Touch y z)
    (ex : G.nbr P x = {A,y,z}) (ey : G.nbr P y = {A,x,z}) :
    G.Touch A z := by
  by_contra hn
  have ht := twin_degree hp hfour hA deg bad hx hy hxa hya hyx hax hay hn ex ey
  obtain ⟨w,hw,hwx,hwy⟩ := outside_pair (deg z hz hza) x y
  obtain ⟨hwP,hwz,hzw⟩ := mem_nbr.mp hw
  have hwa : w ≠ A := fun he => hn (he ▸ touch_sym hzw)
  have ez := precisely ht hyx.symm hwx.symm hwy.symm
    (mem_nbr.mpr ⟨hx,hzx.symm,touch_sym hxz⟩)
    (mem_nbr.mpr ⟨hy,hzy.symm,touch_sym hyz⟩) hw
  have notx : ¬ G.Touch x w := by
    intro h
    have hmem := mem_nbr.mpr ⟨hwP,hwx,h⟩
    rw [ex] at hmem
    simp [hwa,hwy,hwz] at hmem
  have noty : ¬ G.Touch y w := by
    intro h
    have hmem := mem_nbr.mpr ⟨hwP,hwy,h⟩
    rw [ey] at hmem
    simp [hwa,hwx,hwz] at hmem
  obtain ⟨u,hu,huz,hux⟩ := outside_pair (deg w hwP hwa) z x
  obtain ⟨huP,huw,hwu⟩ := mem_nbr.mp hu
  have huy : u ≠ y := fun he => noty (he ▸ touch_sym hwu)
  have hd : 3 ≤ #(G.nbr (fuse P z w) (z ∪ w)) :=
    three_nbr hyx.symm hux.symm huy.symm
      (fused_nbr hp hz hwP hwz.symm hx hzx.symm hwx.symm (.inl (touch_sym hxz)))
      (fused_nbr hp hz hwP hwz.symm hy hzy.symm hwy.symm (.inl (touch_sym hyz)))
      (fused_nbr hp hz hwP hwz.symm huP huz huw (.inr hwu))
  obtain ⟨t,htP,_,htz,htw,_,htZ,htW⟩ :=
    common hp hfour hA deg bad hz hwP hwz.symm hzw (.inr hd) hwa
  have hmem := mem_nbr.mpr ⟨htP,htz,touch_sym htZ⟩
  rw [ez] at hmem
  simp only [mem_insert,mem_singleton] at hmem
  rcases hmem with rfl|rfl|rfl
  · exact notx htW
  · exact noty htW
  · exact htw rfl

private theorem dirac [Fintype V] (hs : G.Subcubic) (hc : ¬ G.Carved 3 univ) :
    ∃ P, G.Blocks P ∧ ∃ A ∈ P, ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P,
      x ≠ A ∧ y ≠ A ∧ z ≠ A ∧ y ≠ x ∧ z ≠ x ∧ z ≠ y ∧
      G.Touch A x ∧ G.Touch A y ∧ G.Touch A z ∧
      G.Touch x y ∧ G.Touch x z ∧ G.Touch y z := by
  obtain ⟨P,A,hp,hfour,hA,⟨x,hx⟩,deg,bad⟩ := rooting hs hc
  obtain ⟨hxP,hxa,hax⟩ := mem_nbr.mp hx
  obtain ⟨y,hy,hya,_,hyx,hdy,hya',hyx'⟩ :=
    common hp hfour hA deg bad hA hxP hxa.symm hax (.inl rfl) hxa
  obtain ⟨z,hz,hza,hzx⟩ := outside_pair (deg y hy hya) A x
  obtain ⟨hzP,hzy,hyz⟩ := mem_nbr.mp hz
  refine ⟨P,hp,A,hA,x,hxP,y,hy,z,hzP,hxa,hya,hza,hyx,hzx,hzy,hax,
    touch_sym hya',?_,touch_sym hyx',?_,hyz⟩
  · by_cases h : G.Touch A z
    · exact h
    have ey := precisely hdy hxa.symm hza.symm hzx.symm
      (mem_nbr.mpr ⟨hA,hya.symm,hya'⟩)
      (mem_nbr.mpr ⟨hxP,hyx.symm,hyx'⟩) hz
    obtain ⟨w,hw,hwy,hwx⟩ := outside_pair (deg z hzP hza) y x
    obtain ⟨hwP,hwz,hzw⟩ := mem_nbr.mp hw
    have hwa : w ≠ A := fun he => h (he ▸ touch_sym hzw)
    have hd : 3 ≤ #(G.nbr (fuse P y z) (y ∪ z)) :=
      three_nbr hxa.symm hwa.symm hwx.symm
        (fused_nbr hp hy hzP hzy.symm hA hya.symm hza.symm (.inl hya'))
        (fused_nbr hp hy hzP hzy.symm hxP hyx.symm hzx.symm (.inl hyx'))
        (fused_nbr hp hy hzP hzy.symm hwP hwy hwz (.inr hzw))
    obtain ⟨t,htP,hta,hty,htz,htd,htY,htZ⟩ :=
      common hp hfour hA deg bad hy hzP hzy.symm hyz (.inr hd) hza
    have hmem := mem_nbr.mpr ⟨htP,hty,touch_sym htY⟩
    rw [ey] at hmem
    have htx : t = x := by simpa [hta,htz] using hmem
    subst t
    have ex := precisely htd hya.symm hza.symm hzy.symm
      (mem_nbr.mpr ⟨hA,hxa.symm,touch_sym hax⟩)
      (mem_nbr.mpr ⟨hy,hyx,htY⟩)
      (mem_nbr.mpr ⟨hzP,hzx,htZ⟩)
    exact twin_clique hp hfour hA deg bad hxP hy hzP hxa hya hyx hza hzx hzy hax
      (touch_sym hya') htZ hyz ex ey
  · by_contra h
    have ey := precisely hdy hxa.symm hza.symm hzx.symm
      (mem_nbr.mpr ⟨hA,hya.symm,hya'⟩)
      (mem_nbr.mpr ⟨hxP,hyx.symm,hyx'⟩) hz
    obtain ⟨w,hw,hwy,hwa⟩ := outside_pair (deg z hzP hza) y A
    obtain ⟨hwP,hwz,hzw⟩ := mem_nbr.mp hw
    have hwx : w ≠ x := fun he => h (he ▸ touch_sym hzw)
    have hd : 3 ≤ #(G.nbr (fuse P y z) (y ∪ z)) :=
      three_nbr hxa.symm hwa.symm hwx.symm
        (fused_nbr hp hy hzP hzy.symm hA hya.symm hza.symm (.inl hya'))
        (fused_nbr hp hy hzP hzy.symm hxP hyx.symm hzx.symm (.inl hyx'))
        (fused_nbr hp hy hzP hzy.symm hwP hwy hwz (.inr hzw))
    obtain ⟨t,htP,hta,hty,htz,_,htY,htZ⟩ :=
      common hp hfour hA deg bad hy hzP hzy.symm hyz (.inr hd) hza
    have hmem := mem_nbr.mpr ⟨htP,hty,touch_sym htY⟩
    rw [ey] at hmem
    have htx : t = x := by simpa [hta,htz] using hmem
    exact h (htx ▸ htZ)

/-- A loopless subcubic multigraph of carving width greater than three
    has a K₄ minor, specified by the four connected branch sets. -/
theorem tetra_minor [Fintype V] (G : Graph V E) (hs : G.Subcubic) (hc : ¬ G.Carved 3 univ) :
    ∃ f : Fin 4 → Finset V, (∀ i, G.Bond (f i)) ∧
      (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧
      (∀ i j, i ≠ j → G.Touch (f i) (f j)) := by
  obtain ⟨P,hp,A,hA,x,hx,y,hy,z,hz,hxa,hya,hza,hyx,hzx,hzy,
    hax,hay,haz,hxy,hxz,hyz⟩ := dirac hs hc
  let f : Fin 4 → Finset V := ![A,x,y,z]
  have hf : ∀ i, f i ∈ P := by
    intro i
    fin_cases i <;> simp [f,hA,hx,hy,hz]
  refine ⟨f,fun i => hp.1 _ (hf i),?_,?_⟩
  · intro i j hij
    apply hp.2 _ (hf i) _ (hf j)
    fin_cases i <;> fin_cases j <;>
      simp [f,hxa,hya,hza,hyx,hzx,hzy,Ne.symm hxa,Ne.symm hya,Ne.symm hza,
        Ne.symm hyx,Ne.symm hzx,Ne.symm hzy] at hij ⊢
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [f,hax,hay,haz,hxy,hxz,hyz,touch_sym hax,touch_sym hay,touch_sym haz,
        touch_sym hxy,touch_sym hxz,touch_sym hyz] at hij ⊢

end Carve.Graph
end

/-! # Pulling carvings back along routings
Every edge crossing a cut of the pole set must use a different edge of the
original cut.  The connected bundles may branch and share vertices. -/
noncomputable section
namespace Carve.Graph
open Finset
variable {V E V' E' : Type} [DecidableEq V] [Fintype E]
    [DecidableEq V'] [Fintype E'] [Fintype V']
    {G : Graph V E} {H : Graph V' E'} {s : Finset V} {L : ℕ}

namespace Route
variable (R : G.Route H)

def poles (s : Finset V) : Finset V' :=
  univ.filter fun x => R.pole x ∈ s

@[simp] lemma mem_poles (i : V') : i ∈ R.poles s ↔ R.pole i ∈ s := by
  simp [poles]

/-- If a routed bundle avoids the cut then all its endpoints lie on the same side. -/
private lemma endpoint {e : E} {v : V} (h : e ∈ G.rim {v}) (hn : e ∉ G.rim s) :
    G.src e ∈ s ↔ v ∈ s := by
  simp only [mem_rim, mem_singleton] at h hn
  grind

variable [DecidableEq E']

lemma cross {j : E'} (hj : j ∈ H.rim (R.poles s)) :
    ∃ e ∈ G.rim s, R.label e = some j := by
  obtain ⟨a,ha,hja⟩ := R.reach _ _ (H.source_rim j)
  obtain ⟨b,hb,hjb⟩ := R.reach _ _ (H.target_rim j)
  by_contra h
  have avoid : ∀ i, R.label i = some j → i ∉ G.rim s := fun i hi hi' => h ⟨i,hi',hi⟩
  have same : G.src a ∈ s ↔ G.src b ∈ s := by
    have path := R.connected j a b hja hjb
    clear hb hjb
    induction path with
    | refl => rfl
    | @tail i k path step ih =>
      obtain ⟨hi,hk,v,hiv,hkv⟩ := step
      exact ih.trans ((endpoint hiv (avoid _ hi)).trans (endpoint hkv (avoid _ hk)).symm)
  have hp := (endpoint ha (avoid _ hja)).symm.trans (same.trans (endpoint hb (avoid _ hjb)))
  simp only [mem_rim,mem_poles] at hj
  tauto

lemma cut_le (s : Finset V) : #(H.rim (R.poles s)) ≤ #(G.rim s) := by
  have hsub : (H.rim (R.poles s)).image some ⊆ (G.rim s).image R.label := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    exact mem_image.mpr (R.cross he)
  have h := card_le_card hsub
  rw [card_image_of_injective _ (Option.some_injective E')] at h
  exact h.trans card_image_le

/-- The complete carving argument works by pullback, with empty leaves allowed. -/
theorem pullback (hc : G.Carved L s) : H.Carved L (R.poles s) := by
  induction hc with
  | empty =>
    rw [show R.poles ∅ = ∅ by ext; simp]
    exact .empty
  | leaf v h =>
    have hsmall : #(R.poles {v}) ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      simp only [mem_poles,mem_singleton] at hi hj
      exact R.pole.injective (hi.trans hj.symm)
    rcases Nat.eq_zero_or_pos #(R.poles {v}) with h₀|hpos
    · rw [card_eq_zero.mp h₀]
      exact .empty
    obtain ⟨w,hw⟩ := card_eq_one.mp (show #(R.poles {v}) = 1 by omega)
    have hw' := (R.cut_le _).trans h
    rw [hw] at hw' ⊢
    exact .leaf w hw'
  | @join u v h _ _ hcut ih₁ ih₂ =>
    have hd : Disjoint (R.poles u) (R.poles v) := by
      apply disjoint_left.mpr
      intro x hx hx'
      exact disjoint_left.mp h ((R.mem_poles x).mp hx) ((R.mem_poles x).mp hx')
    have he : R.poles (u ∪ v) = R.poles u ∪ R.poles v := by ext; simp
    have hcut' := (R.cut_le _).trans hcut
    rw [he] at hcut' ⊢
    exact .join hd ih₁ ih₂ hcut'

include R in
theorem carved [Fintype V] (hc : G.Carved L univ) : H.Carved L univ := by
  have h := R.pullback hc
  rw [show R.poles univ = univ by ext; simp] at h
  exact h

end Route

private lemma small_k4 {t : Finset (Fin 4)} (h : K4.graph.Carved 3 t) : #t ≤ 1 := by
  induction h with
  | empty => simp
  | leaf => simp
  | @join u v _ _ _ h h₁ h₂ =>
    have pair : ∀ t : Finset (Fin 4), #t = 2 → #(K4.graph.rim t) = 4 := by decide
    have hne : #(u ∪ v) ≠ 2 := by
      intro he
      rw [pair _ he] at h
      omega
    have := card_union_le u v
    omega

private theorem carved_le (h : G.Carved L s) : ∀ v ∈ s, #(G.rim {v}) ≤ L := by
  induction h with
  | empty => simp
  | leaf v h => simpa using h
  | join _ _ _ _ ih₁ ih₂ =>
    intro v hv
    exact (mem_union.mp hv).elim (ih₁ v) (ih₂ v)

variable [Fintype V]

theorem carved_subcubic (G : Graph V E) (h : G.Carved 3 univ) : G.Subcubic :=
  fun v => carved_le h v (mem_univ v)

theorem no_tetra_route (G : Graph V E) (h : G.Carved 3 univ) (R : G.Route K4.graph) :
    False := by
  have := small_k4 (R.carved h)
  simp at this

variable [DecidableEq E]

/-- Characterization by degree and the single routing obstruction, allowing
    parallel edges. No assumptions about arithmetic complexity. -/
theorem carved_iff_no_tetra (G : Graph V E) :
    G.Carved 3 univ ↔ G.Subcubic ∧ ¬ Nonempty (G.Route K4.graph) := by
  refine ⟨fun h => ⟨G.carved_subcubic h,fun ⟨R⟩ => G.no_tetra_route h R⟩,?_⟩
  rintro ⟨hs,hr⟩
  by_contra h
  obtain ⟨_,hb,hd,ht⟩ := G.tetra_minor hs h
  exact hr (tetra_route hb hd ht)

end Carve.Graph
end

/-! # Cubic local bounds without fast multiplication

If every internal node of a carving sees at most three distinct edge
labels, ordinary three-loop matrix multiplication suffices. In a carving
of width at most three, the only excluded local formats are permutations
of (2, 1, 1). This upper bound needs no matrix-exponent assumption. -/

noncomputable section
namespace Carve
open Finset Carve.Model Integral

variable {F : Type*} [Field F] {i j k : ℕ}

lemma dot_cost (p : Pos i j) (s : Finset (Fin k)) :
    ∃ T, Build (initial F i j k) (s.card * 2) T ∧
      ∑ l ∈ s, input F (.inl (p.1,l)) * input F (.inr (l,p.2)) ∈ T := by
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,Nat.zero_mul,sum_empty]
    exact ⟨_,.nil,Or.inl ⟨0,map_zero _⟩⟩
  | @insert l s hl ih =>
    obtain ⟨T,b,h⟩ := ih
    rw [card_insert_of_notMem hl, Nat.succ_mul, sum_insert hl]
    let u := b.mul (retain b (Or.inr ⟨.inl (p.1,l),rfl⟩))
      (retain b (Or.inr ⟨.inr (l,p.2),rfl⟩))
    exact ⟨_,u.add (Or.inl rfl) (Or.inr h),Or.inl rfl⟩

lemma table_cost (s : Finset (Pos i j)) :
    ∃ T, Build (initial F i j k) (s.card * (k * 2)) T ∧
      ∀ p ∈ s, output F (k := k) p ∈ T := by
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,Nat.zero_mul]
    exact ⟨_,.nil,by simp⟩
  | @insert p s hp ih =>
    obtain ⟨T,b,h⟩ := ih
    obtain ⟨_,a,ha⟩ := dot_cost (F := F) p (univ : Finset (Fin k))
    rw [card_univ,Fintype.card_fin] at a
    obtain ⟨U,c,hc⟩ := replay a (retain b)
    rw [card_insert_of_notMem hp,Nat.succ_mul]
    refine ⟨_,concatenate b c,fun p' hp' => ?_⟩
    rcases mem_insert.mp hp' with rfl|hx
    · exact hc ha
    · exact retain c (h _ hx)

theorem naive_mm (i j k : ℕ) : Computes F i j k (i*j*(k*2)) := by
  obtain ⟨T,h,hu⟩ := table_cost (F := F) (k := k) (univ : Finset (Pos i j))
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact ⟨_,h,fun p => hu p (mem_univ p)⟩

theorem cubic_mm {a b c : ℕ} (h : a + b + c ≤ 3) :
    Admissible F a b c 3 := by
  intro ε he
  refine ⟨2,by positivity,fun n hn => ?_⟩
  rw [side_nat,side_nat,side_nat]
  refine ⟨_,naive_mm _ _ _,?_⟩
  rw [← Nat.mul_assoc, ← pow_add, ← pow_add, Nat.mul_comm]
  push_cast
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
    (by have : ((a + b + c : ℕ) : ℝ) ≤ 3 := by exact_mod_cast h
        linarith)) (by positivity)

namespace Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)

inductive Safe : Finset V → Prop where
  | empty : Safe ∅
  | leaf (v : V) (h : (G.rim {v}).card ≤ 3) : Safe {v}
  | join {s t : Finset V} (hd : Disjoint s t) (hs : Safe s) (ht : Safe t)
      (h : (G.rim s ∪ G.rim t).card ≤ 3) : Safe (s ∪ t)

lemma Safe.carved {G : Graph V E} {s : Finset V} (p : G.Safe s) : G.Carved 3 s := by
  induction p with
  | empty => exact .empty
  | leaf v h => exact .leaf v h
  | @join s t hd _ _ h hs ht =>
    refine .join hd hs ht (le_trans (card_le_card ?_) h)
    rw [G.rim_merge hd]
    exact union_subset_union sdiff_subset sdiff_subset

theorem fast_safe {s : Finset V} (carve : G.Safe s) :
    G.Fast F s 3 := by
  induction carve with
  | empty =>
    intro ε hε
    refine ⟨1,one_pos,fun n hn => ⟨0,_,.nil,fun q => ?_,by simp only [Nat.cast_zero]; positivity⟩⟩
    rw [table, inner_empty, addOver_empty, raw, prod_empty]
    exact Or.inl ⟨1,map_one _⟩
  | leaf v _ =>
    intro ε hε
    refine ⟨1,one_pos,fun n hn => ⟨0,_,.nil,fun q => ?_,by simp only [Nat.cast_zero]; positivity⟩⟩
    rw [table, inner_singleton, addOver_empty, raw, prod_singleton]
    exact Or.inr ⟨_,rfl⟩
  | @join s t hd _ _ h ihs iht =>
    have hsum : (G.rim s \ G.rim t).card + (G.rim t \ G.rim s).card +
        (G.rim s ∩ G.rim t).card ≤ 3 := by
      have h₁ := card_sdiff_add_card_inter (G.rim s) (G.rim t)
      have h₂ := card_sdiff_add_card_inter (G.rim t) (G.rim s)
      rw [inter_comm] at h₂
      have h₃ := card_union_add_card_inter (G.rim s) (G.rim t)
      omega
    intro ε hε
    obtain ⟨A,hA,fa⟩ := ihs ε hε
    obtain ⟨B,hB,fb⟩ := iht ε hε
    obtain ⟨C,hC,fc⟩ := cubic_mm (F := F) hsum ε hε
    refine ⟨A+B+C,by positivity,fun n hn => ?_⟩
    obtain ⟨a,Ta,ba,ha,hca⟩ := fa n hn
    obtain ⟨b,Tb,bb,hb,hcb⟩ := fb n hn
    obtain ⟨c,pc,hcc⟩ := fc n hn
    obtain ⟨U,bu,hu⟩ := replay bb (retain ba)
    have cs : ∀ d : F, algebraMap F _ d ∈ U :=
      fun d => retain bu (retain ba (Or.inl ⟨d,rfl⟩))
    obtain ⟨T,bc,hc⟩ := G.merge_cost MvPolynomial.X (fun _ => (⟨0,hn⟩ : Fin n))
      hd cs (fun q => retain bu (ha q)) (fun q => hu (hb q)) pc
    refine ⟨a+b+c,T,concatenate (concatenate ba bu) bc,hc,?_⟩
    push_cast
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add hca hcb) hcc

variable [Fintype V] (F)

theorem admissible_of_safe (h : G.Safe univ) : G.Admits F 3 := by
  intro ε hε
  obtain ⟨C,hC,hc⟩ := G.fast_safe (F := F) h ε hε
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨m,T,ba,ht,cost⟩ := hc n hn
  refine ⟨m,T,ba,?_,cost⟩
  rw [G.contraction_table (fun _ => ⟨0,hn⟩)]
  exact ht _

theorem tau_of_safe (h : G.Safe univ) : G.tau F ≤ 3 :=
  csInf_le ⟨0,fun r hr => hr.1⟩ ⟨by positivity, G.admissible_of_safe F h⟩
end Graph
end Carve
end

/-! Three edges between disjoint connected vertex sets force a theta
routing. On each shore take a median of the contact points; simplicity
ensures that one of the resulting three wires can be split. -/

noncomputable section
namespace Carve.Graph
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Graph V E} {s t : Finset V} {x y z : V} {A B C D : Finset E}

lemma theta_from_split (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : G.Track A x y) (b : G.Track B x y) (c : G.Track C x z) (d : G.Track D y z)
    (ab : Disjoint A B) (ac : Disjoint A (C ∪ D)) (bc : Disjoint B (C ∪ D))
    (cd : Disjoint C D) : Nonempty (G.Route Theta.graph) := by
  let p : Fin 3 ↪ V := ⟨![x,y,z],by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm xy,Ne.symm xz,Ne.symm yz]⟩
  let W : Fin 4 → Finset E := ![A,B,C,D]
  refine routable p W ?_ ?_
  · intro i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  · obtain ⟨ac,ad⟩ := disjoint_union_right.mp ac
    obtain ⟨bc,bd⟩ := disjoint_union_right.mp bc
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [W,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm] at *

def Cross (G : Graph V E) (s t : Finset V) (e : E) (u v : V) :=
  u ∈ s ∧ v ∈ t ∧ ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))

variable {e f : E} {u v u' v' : V}
lemma cross_ends (d : Disjoint s t) (he : e ∈ G.rim s ∩ G.rim t) :
    ∃ u v, G.Cross s t e u v := by
  simp only [mem_inter,mem_rim] at he
  unfold Cross
  rw [disjoint_left] at d
  rcases he with ⟨hs,ht⟩
  rcases hs with h|h
  · exact ⟨G.src e,G.dst e,h.1,by grind,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨G.dst e,G.src e,h.2,by grind,Or.inr ⟨rfl,rfl⟩⟩

lemma cross_disj (d : Disjoint s t) (he : e ∈ G.rim s ∩ G.rim t)
    (hf : f ∈ G.rim s ∩ G.rim t) (ne : e ≠ f)
    (a : A ⊆ G.inner s) (b : B ⊆ G.inner t) (c : C ⊆ G.inner s) (g : D ⊆ G.inner t)
    (ac : Disjoint A C) (bd : Disjoint B D) :
    Disjoint (A ∪ {e} ∪ B) (C ∪ {f} ∪ D) := by
  have hst := (G.disj_inner_hit d).mono_right (G.inner_subset_hit t)
  have es : Disjoint {e} (G.inner s) :=
    G.disj_inner_rim.symm.mono_left (singleton_subset_iff.mpr (mem_inter.mp he).1)
  have et : Disjoint {e} (G.inner t) :=
    G.disj_inner_rim.symm.mono_left (singleton_subset_iff.mpr (mem_inter.mp he).2)
  have fs : Disjoint (G.inner s) {f} :=
    G.disj_inner_rim.mono_right (singleton_subset_iff.mpr (mem_inter.mp hf).1)
  have ft : Disjoint (G.inner t) {f} :=
    G.disj_inner_rim.mono_right (singleton_subset_iff.mpr (mem_inter.mp hf).2)
  simp only [disjoint_union_left]
  simp only [disjoint_union_right]
  exact ⟨⟨⟨⟨ac,fs.mono_left a⟩,hst.mono a g⟩,
    ⟨⟨es.mono_right c,disjoint_singleton.mpr ne⟩,et.mono_right g⟩⟩,
    ⟨⟨hst.symm.mono b c,ft.mono_left b⟩,bd⟩⟩

lemma cross_split (d : Disjoint s t) (hx : x ∈ s) (hy : y ∈ t)
    (he : e ∈ G.rim s ∩ G.rim t) (h : G.Cross s t e u v) (long : ¬(u = x ∧ v = y))
    (a : G.Track A x y) (b : G.Track B x y) (c : G.Leg s x u C) (g : G.Leg t y v D)
    (ab : Disjoint A B) (ac : Disjoint A (C ∪ {e} ∪ D)) (bc : Disjoint B (C ∪ {e} ∪ D)) :
    Nonempty (G.Route Theta.graph) := by
  have xy : x ≠ y := disjoint_iff_ne.mp d _ hx _ hy
  have cd : Disjoint C D := (G.disj_inner_hit d).mono c.1 (g.1.trans (G.inner_subset_hit t))
  have ce : Disjoint C {e} :=
    G.disj_inner_rim.mono c.1 (singleton_subset_iff.mpr (mem_inter.mp he).1)
  have ed : Disjoint {e} D :=
    G.disj_inner_rim.symm.mono (singleton_subset_iff.mpr (mem_inter.mp he).2) g.1
  have tr : G.Track {e} u v := edge_case h.2.2
  by_cases hu : x = u
  · have yv : y ≠ v := fun hv => long ⟨hu.symm,hv.symm⟩
    exact theta_from_split xy (disjoint_iff_ne.mp d _ hx _ h.2.1) yv
      a b (c.2.join tr) g.2 ab ac bc (disjoint_union_left.mpr ⟨cd,ed⟩)
  · rw [union_assoc,union_comm ({e} : Finset E)] at ac bc
    exact theta_from_split xy hu (disjoint_iff_ne.mp d.symm _ hy _ h.1)
      a b c.2 (g.2.join tr.flip) ab ac bc (disjoint_union_right.mpr ⟨cd,ce⟩)

theorem theta_of_three (simple : G.Simple) (d : Disjoint s t)
    (hs : G.Bond s) (ht : G.Bond t) (many : 2 < (G.rim s ∩ G.rim t).card) :
    Nonempty (G.Route Theta.graph) := by
  obtain ⟨e,he,f,hf,g,hg,ef,eg,fg⟩ := two_lt_card.mp many
  obtain ⟨i,u,a⟩ := cross_ends d he
  obtain ⟨j,v,b⟩ := cross_ends d hf
  obtain ⟨k,w,c⟩ := cross_ends d hg
  obtain ⟨x,hx,A,B,C,ha,hb,hc,ab,ac,bc⟩ := bond_fans hs i a.1 j b.1 k c.1
  obtain ⟨y,hy,D,L,M,hd,hl,hm,dl,dm,lm⟩ := bond_fans ht u a.2.1 v b.2.1 w c.2.1
  have ef' := cross_disj d he hf ef ha.1 hd.1 hb.1 hl.1 ab dl
  have eg' := cross_disj d he hg eg ha.1 hd.1 hc.1 hm.1 ac dm
  have fg' := cross_disj d hf hg fg hb.1 hl.1 hc.1 hm.1 bc lm
  have tg := (hc.2.join (edge_case c.2.2)).join hm.2.flip
  by_cases sh : i = x ∧ u = y
  · have long : ¬(j = x ∧ v = y) := by
      intro sh'
      apply ef
      apply simple
      have := a.2.2
      have := b.2.2
      grind
    exact cross_split d hx hy hf b long ((ha.2.join (edge_case a.2.2)).join hd.2.flip)
      tg hb hl eg' ef' fg'.symm
  · exact cross_split d hx hy he a sh ((hb.2.join (edge_case b.2.2)).join hl.2.flip)
      tg ha hd fg' ef'.symm eg'.symm

end Carve.Graph
end

noncomputable section
namespace Carve.Graph
open Finset
/-! # Safe carving or a theta routing

Work with partitions into connected safe blocks. In the absence of a
merge, take a minimal nonempty family of blocks U with at most one edge
to the outside. Every proper nonempty split of U has at least two
crossing edges. Consequently, after removing any block the other blocks
remain connected: two components would require four edges into the
removed block. Any non-exposed block of degree three now forces a theta
via the three-crossing lemma. Otherwise all but possibly one block of U
have degree at most two, giving a safe merge. A one-block minimal shore
which cannot merge is isolated and can simply be set aside. -/
namespace Cactus
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Graph V E} {P Q R U : Finset (Finset V)} {A B C : Finset V}

def body (P : Finset (Finset V)) := P.biUnion id

@[simp] lemma body_single (A : Finset V) : body {A} = A := by simp [body]
@[simp] lemma body_empty : body (∅ : Finset (Finset V)) = ∅ := by simp [body]
lemma body_union (P Q : Finset (Finset V)) : body (P ∪ Q) = body P ∪ body Q := union_biUnion
lemma body_insert (A : Finset V) (P : Finset (Finset V)) : body (insert A P) = A ∪ body P :=
  biUnion_insert
lemma body_erase (h : A ∈ P) : A ∪ body (P.erase A) = body P := by
  rw [← body_insert,insert_erase h]

structure Blocks (G : Graph V E) (P : Finset (Finset V)) : Prop where
  sep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
  bond : ∀ A ∈ P, G.Bond A
  safe : ∀ A ∈ P, G.Safe A

lemma Blocks.sub (hp : Blocks G P) (h : Q ⊆ P) : Blocks G Q := by
  exact ⟨fun a ha b hb => hp.sep a (h ha) b (h hb),fun a ha => hp.bond a (h ha),
    fun a ha => hp.safe a (h ha)⟩

lemma Blocks.disj (hp : Blocks G P) (hq : Q ⊆ P) (hr : R ⊆ P) (d : Disjoint Q R) :
    Disjoint (body Q) (body R) := by
  unfold body
  rw [disjoint_biUnion_left]
  intro a ha
  rw [disjoint_biUnion_right]
  intro b hb
  exact hp.sep a (hq ha) b (hr hb) (disjoint_iff_ne.mp d a ha b hb)

lemma Blocks.disj_erase (hp : Blocks G P) (ha : A ∈ P) : Disjoint A (body (P.erase A)) := by
  rw [body,disjoint_biUnion_right]
  intro b hb
  exact hp.sep A ha b (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm

lemma Blocks.bound (hp : Blocks G P) (ha : A ∈ P) : (G.rim A).card ≤ 3 :=
  G.width (hp.safe _ ha).carved

lemma rim_union (G : Graph V E) (A B : Finset V) : G.rim (A ∪ B) ⊆ G.rim A ∪ G.rim B := by
  intro e he
  simp only [mem_rim,mem_union] at *
  grind

lemma hit_iff {e : E} (d : Disjoint A B) (he : e ∈ G.rim A) :
    e ∈ G.rim B ↔ e ∉ G.rim (A ∪ B) := by
  rw [G.rim_merge d]
  simp only [mem_union,mem_sdiff,he]
  tauto

omit [DecidableEq E] in
lemma touch_of_hit {e : E} (d : Disjoint A B) (ha : e ∈ G.rim A) (hb : e ∈ G.rim B) :
    G.Touch A B := by
  refine ⟨e,?_⟩
  rw [disjoint_left] at d
  simp only [mem_rim] at *
  grind

omit [DecidableEq E] in
lemma across {e : E}
    (hb : e ∈ G.rim (body Q)) : ∃ B ∈ Q, e ∈ G.rim B := by
  simp only [mem_rim,body,mem_biUnion,id_eq] at hb
  rcases hb with ⟨⟨b,hb,h⟩,hn⟩|⟨hn,⟨b,hb,h⟩⟩
  · refine ⟨b,hb, (G.mem_rim b e).mpr (Or.inl ⟨h,?_⟩)⟩
    exact fun he => hn ⟨b,hb,he⟩
  · refine ⟨b,hb, (G.mem_rim b e).mpr (Or.inr ⟨?_,h⟩)⟩
    exact fun he => hn ⟨b,hb,he⟩

lemma two_cross (d : Disjoint A B) (ha : 2 ≤ (G.rim A).card) (hb : 2 ≤ (G.rim B).card)
    (hu : (G.rim (A ∪ B)).card ≤ 1) : 2 ≤ (G.rim A ∩ G.rim B).card := by
  have h₁ := card_sdiff_add_card_inter (G.rim A) (G.rim B)
  have h₂ := card_sdiff_add_card_inter (G.rim B) (G.rim A)
  rw [inter_comm] at h₂
  have pd : Disjoint (G.rim A \ G.rim B) (G.rim B \ G.rim A) := by
    simp only [disjoint_left,mem_sdiff]
    grind
  rw [G.rim_merge d,card_union_of_disjoint pd] at hu
  omega

structure Shore (G : Graph V E) (U : Finset (Finset V)) : Prop extends Blocks G U where
  narrow : (G.rim (body U)).card ≤ 1
  minimal : ∀ Q, Q ⊂ U → Q.Nonempty → 2 ≤ (G.rim (body Q)).card

lemma Shore.cut (h : Shore G U) (hq : Q.Nonempty) (hr : R.Nonempty)
    (d : Disjoint Q R) (e : Q ∪ R = U) :
    2 ≤ (G.rim (body Q) ∩ G.rim (body R)).card := by
  subst U
  have q : Q ⊂ Q ∪ R := by
    obtain ⟨x,hx⟩ := hr
    exact (ssubset_iff_of_subset subset_union_left).mpr
      ⟨x,mem_union_right _ hx,disjoint_right.mp d hx⟩
  have r : R ⊂ Q ∪ R := by
    obtain ⟨x,hx⟩ := hq
    exact (ssubset_iff_of_subset subset_union_right).mpr
      ⟨x,mem_union_left _ hx,disjoint_left.mp d hx⟩
  exact two_cross (h.toBlocks.disj q.1 r.1 d)
    (h.minimal _ q hq) (h.minimal _ r hr) (by rw [← body_union]; exact h.narrow)

lemma split_cost (u : Shore G U) (hq : Q.Nonempty)
    (d : Disjoint Q (insert A R)) (e : Q ∪ insert A R = U)
    (sep : Disjoint (G.rim (body Q)) (G.rim (body R))) :
    2 ≤ (G.rim (body Q) ∩ G.rim A).card := by
  refine le_trans (u.cut hq ⟨A,mem_insert_self ..⟩ d e) (card_le_card ?_)
  rw [body_insert]
  intro i hi
  refine mem_inter.mpr ⟨(mem_inter.mp hi).1,?_⟩
  exact (mem_union.mp (rim_union G _ _ (mem_inter.mp hi).2)).resolve_right
    (disjoint_left.mp sep (mem_inter.mp hi).1)

lemma Shore.bond_rest (u : Shore G U) (ha : A ∈ U) (hn : (U.erase A).Nonempty) :
    G.Bond (body (U.erase A)) := by
  classical
  let W := (U.erase A).powerset.filter (fun Q => Q.Nonempty ∧ G.Bond (body Q))
  have nw : W.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    refine ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      singleton_nonempty _,?_⟩⟩
    rw [body_single]; exact u.bond _ (mem_erase.mp hx).2
  obtain ⟨Q,hq,maxq⟩ := W.exists_max_image card nw
  obtain ⟨qsub,ne,qb⟩ := mem_filter.mp hq
  have sub := mem_powerset.mp qsub
  by_cases eq : Q = U.erase A
  · exact eq ▸ qb
  let R := U.erase A \ Q
  have nr : R.Nonempty := sdiff_nonempty.mpr (fun k => eq (Subset.antisymm sub k))
  have d : Disjoint Q R := disjoint_sdiff
  have rsub : R ⊆ U.erase A := sdiff_subset
  have whole : Q ∪ R = U.erase A := union_sdiff_of_subset sub
  have ss := sub.trans (erase_subset A U)
  have sr := rsub.trans (erase_subset A U)
  have sep : Disjoint (G.rim (body Q)) (G.rim (body R)) := by
    rw [disjoint_left]
    intro i hq hr
    obtain ⟨B,hb,hi⟩ := across hr
    have nh := disjoint_right.mp d hb
    have dis : Disjoint (body Q) B := by
      rw [← body_single B]
      exact u.toBlocks.disj ss (singleton_subset_iff.mpr (sr hb))
        (disjoint_singleton_right.mpr nh)
    have hnew : insert B Q ∈ W := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨rsub hb,sub⟩),
        ⟨B,mem_insert_self ..⟩,?_⟩
      rw [body_insert,union_comm]
      exact .join dis qb (u.bond B (sr hb)) (touch_of_hit dis hq hi)
    have := maxq _ hnew
    rw [card_insert_of_notMem nh] at this
    omega
  have qa : A ∉ Q := fun h => notMem_erase _ _ (sub h)
  have ra : A ∉ R := fun h => notMem_erase _ _ (rsub h)
  have lo := split_cost (A:=A) u ne (disjoint_insert_right.mpr ⟨qa,d⟩)
    (by rw [union_comm,insert_union,union_comm,whole,insert_erase ha]) sep
  have ro := split_cost (A:=A) u nr (disjoint_insert_right.mpr ⟨ra,d.symm⟩)
    (by rw [union_comm,insert_union,whole,insert_erase ha]) sep.symm
  have costs : (G.rim (body Q) ∩ G.rim A).card + (G.rim (body R) ∩ G.rim A).card ≤ 3 := by
    rw [← card_union_of_disjoint (sep.mono inter_subset_left inter_subset_left)]
    exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans
      (u.toBlocks.bound ha)
  omega

/-- At most one block of a minimal shore has an edge to the outside. -/
lemma Shore.exposed (u : Shore G U) (ha : A ∈ U) (hb : B ∈ U)
    (ea : ¬ Disjoint (G.rim A) (G.rim (body U)))
    (eb : ¬ Disjoint (G.rim B) (G.rim (body U))) : A = B := by
  by_contra different
  obtain ⟨e,ae,he⟩ := not_disjoint_iff.mp ea
  obtain ⟨f,bf,hf⟩ := not_disjoint_iff.mp eb
  have eq : e = f := card_le_one.mp u.narrow _ he _ hf
  subst f
  have d := disjoint_left.mp (u.sep _ ha _ hb different)
  have sa : A ⊆ body U := subset_biUnion_of_mem id ha
  have sb : B ⊆ body U := subset_biUnion_of_mem id hb
  simp only [mem_rim] at ae bf he
  grind

lemma Shore.internal (u : Shore G U) (ha : A ∈ U)
    (na : Disjoint (G.rim A) (G.rim (body U))) :
    G.rim A ⊆ G.rim (body (U.erase A)) := by
  intro e he
  rw [hit_iff (u.toBlocks.disj_erase ha) he,body_erase ha]
  exact disjoint_left.mp na he

lemma Shore.small (u : Shore G U) (simple : G.Simple)
    (nt : ¬ Nonempty (G.Route Theta.graph)) (many : 1 < U.card)
    (ha : A ∈ U) (na : Disjoint (G.rim A) (G.rim (body U))) : (G.rim A).card ≤ 2 := by
  by_contra! h
  have hn : (U.erase A).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  apply nt
  refine theta_of_three simple (u.toBlocks.disj_erase ha) (u.bond _ ha) (u.bond_rest ha hn) ?_
  rwa [inter_eq_left.mpr (u.internal ha na)]

def Stuck (G : Graph V E) (P : Finset (Finset V)) :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → G.Touch A B → 3 < (G.rim A ∪ G.rim B).card

lemma Shore.no_stuck (u : Shore G U) (simple : G.Simple)
    (nt : ¬ Nonempty (G.Route Theta.graph)) (many : 1 < U.card) :
    ¬ Stuck G U := by
  intro stuck
  have found : ∃ A ∈ U, Disjoint (G.rim A) (G.rim (body U)) := by
    by_contra! hh
    obtain ⟨A,ha,B,hb,ne⟩ := one_lt_card.mp many
    exact ne (u.exposed ha hb (hh _ ha) (hh _ hb))
  obtain ⟨A,ha,na⟩ := found
  have low := u.small simple nt many ha na
  have big : 2 ≤ (G.rim A).card := by
    have hs : ({A} : Finset (Finset V)) ⊂ U :=
      ⟨singleton_subset_iff.mpr ha,fun h => by have := card_le_card h; simp at this; omega⟩
    simpa using u.minimal _ hs (singleton_nonempty _)
  have all : ∀ e ∈ G.rim A, ∃ B ∈ U, A ≠ B ∧ e ∈ G.rim B ∧
      ¬ Disjoint (G.rim B) (G.rim (body U)) := by
    intro e he
    obtain ⟨B,hb,eb⟩ := across (u.internal ha na he)
    obtain ⟨ne,hb'⟩ := mem_erase.mp hb
    refine ⟨B,hb',ne.symm,eb,?_⟩
    intro nb
    have h := stuck A ha B hb' ne.symm (touch_of_hit (u.sep A ha B hb' ne.symm) he eb)
    have hi := card_pos.mpr (show (G.rim A ∩ G.rim B).Nonempty from ⟨e,mem_inter.mpr ⟨he,eb⟩⟩)
    have := card_union_add_card_inter (G.rim A) (G.rim B)
    have low' := u.small simple nt many hb' nb
    omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (G.rim A).card by omega)
  obtain ⟨B,hb,ne,eb,ex⟩ := all _ he
  have sub : G.rim A ⊆ G.rim B := by
    intro f hf
    obtain ⟨D,hd,_,fd,hx⟩ := all _ hf
    rwa [u.exposed hb hd ex hx]
  have h := stuck A ha B hb ne (touch_of_hit (u.sep A ha B hb ne) he eb)
  rw [union_eq_right.mpr sub] at h
  exact (not_lt_of_ge (u.toBlocks.bound hb)) h

lemma isolated (hp : Blocks G P) (np : P.Nonempty) (closed : G.rim (body P) = ∅)
    (simple : G.Simple) (nt : ¬ Nonempty (G.Route Theta.graph)) (st : Stuck G P) :
    ∃ A ∈ P, G.rim A = ∅ := by
  classical
  let W := P.powerset.filter (fun R => R.Nonempty ∧ (G.rim (body R)).card ≤ 1)
  have nw : W.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,np,by simp [closed]⟩⟩
  obtain ⟨U,hu,small⟩ := W.exists_min_image card nw
  obtain ⟨hsub,hne,hc⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp hsub
  have shore : Shore G U := by
    refine ⟨hp.sub sub, hc, ?_⟩
    intro Q hq nq
    by_contra! low
    have w : Q ∈ W :=
      mem_filter.mpr ⟨mem_powerset.mpr (hq.1.trans sub),nq,by omega⟩
    exact not_lt_of_ge (small _ w) (card_lt_card hq)
  have one : U.card = 1 := by
    have nz := card_pos.mpr hne
    by_contra! ho
    exact shore.no_stuck simple nt (by omega)
      (fun A ha B hb => st A (sub ha) B (sub hb))
  obtain ⟨A,rfl⟩ := card_eq_one.mp one
  have ha := sub (mem_singleton_self A)
  rw [body_single] at hc
  refine ⟨A,ha,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro e he
  have rest : e ∈ G.rim (body (P.erase A)) := by
    rw [hit_iff (hp.disj_erase ha) he,body_erase ha,closed]
    exact notMem_empty _
  obtain ⟨B,hb,eb⟩ := across rest
  obtain ⟨ne,bp⟩ := mem_erase.mp hb
  have stuck := st A ha B bp ne.symm (touch_of_hit (hp.sep A ha B bp ne.symm) he eb)
  have low := hp.bound bp
  have hi := card_pos.mpr (show (G.rim A ∩ G.rim B).Nonempty from ⟨e,mem_inter.mpr ⟨he,eb⟩⟩)
  have := card_union_add_card_inter (G.rim A) (G.rim B)
  omega

lemma shrink (hp : Blocks G P) (hn : ¬ Stuck G P) :
    ∃ Q, Blocks G Q ∧ body Q = body P ∧ Q.card < P.card := by
  unfold Stuck at hn
  push Not at hn
  obtain ⟨A,ha,B,hb,ne,touch,bound⟩ := hn
  let R := (P.erase A).erase B
  have ib : B ∈ P.erase A := mem_erase.mpr ⟨ne.symm,hb⟩
  have sub : R ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have a : A ∉ R := fun h => notMem_erase _ _ (mem_erase.mp h).2
  have b : B ∉ R := notMem_erase _ _
  have sep := hp.sep _ ha _ hb ne
  have bp : G.Bond (A ∪ B) := .join sep (hp.bond _ ha) (hp.bond _ hb) touch
  have sp : G.Safe (A ∪ B) := .join sep (hp.safe _ ha) (hp.safe _ hb) bound
  have d (X) (hx : X ∈ R) : Disjoint (A ∪ B) X :=
    disjoint_union_left.mpr ⟨hp.sep A ha X (sub hx) (fun e => a (e.symm ▸ hx)),
      hp.sep B hb X (sub hx) (fun e => b (e.symm ▸ hx))⟩
  refine ⟨insert (A ∪ B) R, ⟨?_,?_,?_⟩,?_,?_⟩
  · intro X hx Y hy diff
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · contradiction
    · exact d Y hy
    · exact (d X hx).symm
    · exact hp.sep X (sub hx) Y (sub hy) diff
  · intro X hx
    rcases mem_insert.mp hx with rfl|hx
    · exact bp
    · exact hp.bond X (sub hx)
  · intro X hx
    rcases mem_insert.mp hx with rfl|hx
    · exact sp
    · exact hp.safe X (sub hx)
  · rw [body_insert,union_assoc,show R = (P.erase A).erase B from rfl, body_erase ib, body_erase ha]
  · have r := card_lt_card (erase_ssubset ib)
    have p := card_lt_card (erase_ssubset ha)
    exact lt_of_le_of_lt (card_insert_le _ _) (by dsimp [R]; omega)

theorem safe_from_blocks (simple : G.Simple) (nt : ¬ Nonempty (G.Route Theta.graph))
    (hp : Blocks G P) (closed : G.rim (body P) = ∅) : G.Safe (body P) := by
  induction P using (measure (fun p : Finset (Finset V) => p.card)).wf.induction with
  | h P ih =>
    by_cases np : P.Nonempty
    · by_cases st : Stuck G P
      · obtain ⟨A,ha,zero⟩ := isolated hp np closed simple nt st
        have d := hp.disj_erase ha
        have zr : G.rim (body (P.erase A)) = ∅ := by
          rw [← body_erase ha,G.rim_merge d,zero] at closed
          simpa using closed
        rw [← body_erase ha]
        refine .join d (hp.safe _ ha)
          (ih _ (card_lt_card (erase_ssubset ha)) (hp.sub (erase_subset _ _)) zr) ?_
        simp [zero,zr]
      · obtain ⟨Q,q,eq,lt⟩ := shrink hp st
        rw [← eq]
        exact ih Q lt q (by rw [eq,closed])
    · rw [not_nonempty_iff_eq_empty.mp np,body_empty]
      exact .empty

end Cactus
open Cactus

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]

/-- On a simple subcubic graph, the absence of a routed double-edge triangle
forces a carving requiring only cubic local work. -/
theorem theta_or_safe (G : Graph V E) (hs : G.Simple) (hd : G.Subcubic) :
    Nonempty (G.Route Theta.graph) ∨ G.Safe univ := by
  by_cases nt : Nonempty (G.Route Theta.graph)
  · exact Or.inl nt
  let P : Finset (Finset V) := univ.image (fun v : V => {v})
  have all : body P = univ := by
    ext x
    simp [body,P]
  have hp : Cactus.Blocks G P := by
    constructor
    · intro X hx Y hy ne
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hy
      exact disjoint_singleton.mpr (fun h => ne (by rw [h]))
    · intro X hx
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      exact .leaf x
    · intro X hx
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      exact .leaf x (hd x)
  exact Or.inr (all ▸ safe_from_blocks hs nt hp (by rw [all,rim_all]))

end Carve.Graph
end

/-! # The three-neighbor obstruction and theta routing

A route gives three distinct crossing labels on any cut separating its
main poles. Take as one shore the component of the first pole after
deleting the second pole. This witnesses the three-neighbor obstruction.
Conversely the three-crossing lemma gives a route. -/

noncomputable section
namespace Carve.Graph
open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Graph V E} {A : Finset V} {x y : V}

omit [DecidableEq E] in
lemma follow_incident {e : E} (h : e ∈ G.rim {x}) (hx : x ∈ A) (hn : e ∉ G.rim A) :
    e ∈ G.inner A := by
  simp only [mem_inner, mem_rim, mem_singleton] at *
  grind

omit [DecidableEq E] in
lemma follow_inner {e : E} (h : e ∈ G.rim {x}) (he : e ∈ G.inner A) : x ∈ A := by
  simp only [mem_inner, mem_rim, mem_singleton] at *
  grind

omit [DecidableEq E] in
lemma Route.meets_cut {V' E' : Type} [DecidableEq V'] [DecidableEq E'] [Fintype E']
    {H : Graph V' E'} (r : G.Route H) {i k : V'} {j : E'}
    (hi : j ∈ H.rim {i}) (hk : j ∈ H.rim {k}) (h : r.pole i ∈ A) (h' : r.pole k ∉ A) :
    ∃ e ∈ G.rim A, r.label e = some j := by
  by_contra! none
  obtain ⟨a,ha,fa⟩ := r.reach i j hi
  obtain ⟨b,hb,fb⟩ := r.reach k j hk
  have all (e : E) (he : r.label e = some j) : e ∉ G.rim A := fun hr => none _ hr he
  apply h'
  refine follow_inner hb ?_
  have p := r.connected j a b fa fb
  clear fb hb
  induction p with
  | refl => exact follow_incident ha h (all a fa)
  | @tail b c _ step ih =>
    obtain ⟨_,hc,v,hv,hv'⟩ := step
    exact follow_incident hv' (follow_inner hv ih) (all c hc)

omit [DecidableEq E] in
lemma Route.three (r : G.Route Theta.graph) (hx : r.pole 0 ∈ A) (hy : r.pole 1 ∉ A) :
    2 < (G.rim A).card := by
  obtain ⟨a,ha,fa⟩ := r.meets_cut (j:=0) (by decide) (by decide) hx hy
  obtain ⟨b,hb,fb⟩ := r.meets_cut (j:=1) (by decide) (by decide) hx hy
  have ab : a ≠ b := by intro eq; subst b; rw [fa] at fb; contradiction
  by_cases hz : r.pole 2 ∈ A
  · obtain ⟨c,hc,fc⟩ := r.meets_cut (j:=3) (by decide) (by decide) hz hy
    refine two_lt_card.mpr ⟨a,ha,b,hb,c,hc,ab,?_,?_⟩
    · intro eq; subst c; rw [fa] at fc; contradiction
    · intro eq; subst c; rw [fb] at fc; contradiction
  · obtain ⟨c,hc,fc⟩ := r.meets_cut (j:=2) (by decide) (by decide) hx hz
    refine two_lt_card.mpr ⟨a,ha,b,hb,c,hc,ab,?_,?_⟩
    · intro eq; subst c; rw [fa] at fc; contradiction
    · intro eq; subst c; rw [fb] at fc; contradiction

variable [Fintype V]

omit [DecidableEq E] in
lemma large_shore (G : Graph V E) (h : x ≠ y) :
    ∃ A, G.Bond A ∧ x ∈ A ∧ y ∉ A ∧ G.rim A ⊆ G.rim {y} := by
  classical
  let W := univ.filter (fun A : Finset V => G.Bond A ∧ x ∈ A ∧ y ∉ A)
  have nw : W.Nonempty := ⟨{x},mem_filter.mpr
    ⟨mem_univ _,.leaf x,mem_singleton_self _,by simp [h.symm]⟩⟩
  obtain ⟨A,ha,m⟩ := W.exists_max_image card nw
  obtain ⟨ba,xa,ya⟩ := (mem_filter.mp ha).2
  refine ⟨A,ba,xa,ya,?_⟩
  intro e he
  have one (z : V) (hz : z ∉ A) (touch : G.Touch A {z}) : z = y := by
    by_contra ne
    have hs : A ∪ {z} ∈ W := mem_filter.mpr ⟨mem_univ _,
      .join (disjoint_singleton_right.mpr hz) ba (.leaf z) touch,
      mem_union_left _ xa,by simp [ya,Ne.symm ne]⟩
    have := m _ hs
    rw [card_union_of_disjoint (disjoint_singleton_right.mpr hz),card_singleton] at this
    omega
  rw [mem_rim] at he ⊢
  rcases he with ha|ha
  · have := one _ ha.2 ⟨e,Or.inl ⟨ha.1,mem_singleton_self _⟩⟩
    exact Or.inr ⟨by simpa using show G.src e ≠ y from fun eq => ya (eq ▸ ha.1),mem_singleton.mpr this⟩
  · have := one _ ha.1 ⟨e,Or.inr ⟨mem_singleton_self _,ha.2⟩⟩
    exact Or.inl ⟨mem_singleton.mpr this, by simpa using show G.dst e ≠ y from fun eq => ya (eq ▸ ha.2)⟩

/-- A witness against the cactus property: some component of G-v contains
three neighbors of v. It suffices to take any connected set avoiding v. -/
def Three (G : Graph V E) : Prop :=
  ∃ (v : V) (s : Finset V), v ∉ s ∧ G.Bond s ∧ 2 < (G.rim {v} ∩ G.rim s).card

theorem three_iff_theta (G : Graph V E) (hs : G.Simple) :
    G.Three ↔ Nonempty (G.Route Theta.graph) := by
  constructor
  · rintro ⟨v,s,hv,hs',many⟩
    exact theta_of_three hs (disjoint_singleton_left.mpr hv) (.leaf v) hs' many
  · rintro ⟨r⟩
    have h : r.pole 0 ≠ r.pole 1 := r.pole.injective.ne (by decide)
    obtain ⟨A,ba,ha,hy,sub⟩ := G.large_shore h
    refine ⟨_,A,hy,ba,?_⟩
    rw [inter_eq_right.mpr sub]
    exact r.three ha hy
end Carve.Graph
end
