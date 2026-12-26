import KoebeWork.Primal

/-! Strict face count on proper subsets of the vertices.
Use the graph of non-full faces with edges that meet a missing vertex.
Each of its components has at least three boundary darts. After removing
a spanning forest of this graph, the primal graph is still connected. -/

namespace PlanarHost.PackingData

open SimpleGraph Finset Trees
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {a b c : V}
variable (P : PackingData G a b c)

namespace Counts

private theorem three {X : Type u} {x y z : X} {s : Finset X}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    3 ≤ s.card := by
  have sub : ({x,y,z} : Finset X) ⊆ s :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have h := card_le_card sub
  rwa [card_insert_of_notMem (by simp [hxy,hxz]), card_pair hyz] at h

private theorem uniform {X Y : Type u} [Fintype X] [DecidableEq Y] (f : X → Y) (s : Finset Y) (n : ℕ)
    (h : ∀ y, (univ.filter (fun x => f x = y)).card = n) :
    (univ.filter fun x => f x ∈ s).card = s.card * n := by
  have m : Set.MapsTo f ↑(univ.filter fun x => f x ∈ s) ↑s :=
    fun _ hx => (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise m]
  calc
    _ = ∑ _y ∈ s, n := by
      apply sum_congr rfl
      intro y hy
      rw [← h y]
      apply congrArg Finset.card
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact and_iff_right_of_imp fun he => he.symm ▸ hy
    _ = _ := by simp

private theorem keys [Fintype G.Dart] (e : G.edgeSet) :
    (univ.filter fun d => key d = e).card = 2 := by
  obtain ⟨d,rfl⟩ : ∃ d : G.Dart, key d = e := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨⟨(x,y),he⟩,rfl⟩
  have h : (univ.filter fun k => key k = key d) = {d,d.symm} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨key_eq, by rintro (rfl|rfl) <;> simp⟩
  rw [h, card_pair d.symm_ne.symm]

private theorem cut_size [Finite V] (Q : P.Face → Prop) {d : G.Dart}
    (hd : ¬ (Q (P.face d) ↔ Q (P.face d.symm))) {s : Finset G.edgeSet}
    (hs : ∀ e, ¬ (Q (P.face e) ↔ Q (P.face e.symm)) → key e ∈ s) : 3 ≤ s.card := by
  have h' : ¬ (Q (P.face d.symm) ↔ Q (P.face d.symm.symm)) := by
    rw [Dart.symm_symm, iff_comm]
    exact hd
  obtain ⟨e,he,he',hec⟩ := P.cut_no_leaf Q d hd
  obtain ⟨f,hf,hf',hfc⟩ := P.cut_no_leaf Q d.symm h'
  change f.fst = d.snd at hf
  have fstdiff : e.fst ≠ f.fst := by rw [he,hf]; exact d.fst_ne_snd
  refine three (x := key d) (y := key e) (z := key f) ?_ ?_ ?_
    (hs d hd) (hs e hec) (hs f hfc)
  · intro hk
    rcases key_eq hk.symm with hk|hk
    · exact he' hk
    · exact d.snd_ne_fst (hk ▸ he : d.symm.fst = d.fst)
  · intro hk
    rcases key_eq hk.symm with hk|hk
    · exact d.fst_ne_snd (hk ▸ hf : d.fst = d.snd)
    · exact hf' hk
  · intro hk
    rcases key_eq hk with hk|hk
    · exact fstdiff (congrArg (fun k : G.Dart => k.fst) hk)
    · apply he'
      exact Dart.ext _ _ (Prod.ext he (by rw [hk]; exact hf))

variable [Fintype V]

private def inside (G : SimpleGraph V) (s : Finset V) : Finset G.edgeSet :=
  univ.filter (fun e => ∀ x ∈ e.val, x ∈ s)

private theorem mem_inside {s : Finset V} {d : G.Dart} :
    key d ∈ inside G s ↔ d.fst ∈ s ∧ d.snd ∈ s := by
  simp only [inside,mem_filter,mem_univ,true_and,key,Dart.edge,Sym2.mem_iff]
  constructor
  · exact fun h => ⟨h _ (.inl rfl), h _ (.inr rfl)⟩
  · rintro ⟨hx,hy⟩ z (rfl|rfl)
    · exact hx
    · exact hy

private theorem inside_full {s : Finset V} {d : G.Dart} (h : P.Full s (P.face d)) :
    key d ∈ inside G s := by
  obtain ⟨h₁,h₂,_⟩ := (P.full_iff s d).mp h
  exact mem_inside.mpr ⟨h₁,h₂⟩

omit [Fintype V] in
private theorem missing (s : Finset V) (hne : ∃ x : V, x ∉ s) :
    ∃ f : P.Face, ¬ P.Full s f := by
  obtain ⟨x,hx⟩ := hne
  let : Nontrivial V := ⟨a,b,(P.edge _ _ _ P.outer).ne⟩
  obtain ⟨y,hy⟩ := exists_ne x
  obtain ⟨z,hz⟩ := (P.connected x y).nonempty_neighborSet_left hy.symm
  let d : G.Dart := ⟨(x,z),hz⟩
  exact ⟨P.face d, fun h => hx (h d rfl)⟩

/-- On any proper nonempty face set U, at least three darts lead
out of U. Each edge internal to U uses two of the remaining darts. -/
private theorem dartBound (U : Finset P.Face) (h : U.Nonempty) (hne : ∃ f, f ∉ U)
    (B : Finset G.edgeSet) (ends : ∀ d, key d ∈ B → P.face d ∈ U) :
    B.card * 2 + 3 ≤ U.card * 3 := by
  let T := univ.filter (fun d : G.Dart => P.face d ∈ U)
  let R := univ.filter (fun d : G.Dart => key d ∈ B)
  have sub : R ⊆ T := fun d hd => mem_filter.mpr ⟨mem_univ _, ends d (mem_filter.mp hd).2⟩
  have cross : ∃ d, ¬ (P.face d ∈ U ↔ P.face d.symm ∈ U) := by
    by_contra! hc
    obtain ⟨f,hf⟩ := h
    obtain ⟨g,hg⟩ := hne
    exact hg ((P.face_constant (· ∈ U) hc f g).mp hf)
  obtain ⟨d,hd⟩ := cross
  have extra : 3 ≤ ((T \ R).image key).card := by
    refine cut_size P (· ∈ U) hd ?_
    intro e he
    have out : key e ∉ B := fun hb =>
      he (iff_of_true (ends e hb) (ends e.symm (by simpa using hb)))
    by_cases he' : P.face e ∈ U
    · exact mem_image.mpr ⟨e, by simp [R,T,out,he'], rfl⟩
    · have yes : P.face e.symm ∈ U := by
        by_contra hno
        exact he (iff_of_false he' hno)
      exact mem_image.mpr ⟨e.symm, by simp [R,T,out,yes], key_symm e⟩
  rw [← uniform P.face U 3 P.face_fibers, ← uniform key B 2 keys]
  have h₁ := extra.trans card_image_le
  have h₂ := card_sdiff_add_card_eq_card sub
  change R.card + 3 ≤ T.card
  omega

omit [Fintype V] in
private theorem combine {S T : Finset G.edgeSet} (hS : Forest P.face S)
    (hT : Forest P.face T) (sep : ∀ d e, key d ∈ S → key e ∈ T → P.face d ≠ P.face e) :
    Forest P.face (S ∪ T) := by
  intro Q hQ hs he
  by_cases h : ∃ d, Q d ∧ key d ∈ S
  · obtain ⟨d,⟨hd,hdS⟩,leaf⟩ := hS (fun d => Q d ∧ key d ∈ S)
      (fun d => by rw [key_symm,hQ d]) (fun _ hh => hh.2) h
    refine ⟨d,hd,?_⟩
    intro e he' eq
    rcases mem_union.mp (hs e he') with heS|heT
    · exact leaf e ⟨he',heS⟩ eq
    · exact (sep d e hdS heT eq.symm).elim
  · exact hT Q hQ (fun d hd =>
      (mem_union.mp (hs d hd)).resolve_left (fun h' => h ⟨d,hd,h'⟩)) he

/-- Grow trees independently on each connected component. A component
of size k uses k−1 tree edges and has at most 3(k−1)/2 edges in B. -/
private theorem forest (U : Finset P.Face) (h : U.Nonempty) (hne : ∃ f, f ∉ U)
    (B : Finset G.edgeSet) (ends : ∀ d, key d ∈ B → P.face d ∈ U) :
    ∃ T : Finset G.edgeSet, T ⊆ B ∧ Forest P.face T ∧ T.card < U.card ∧
      B.card * 2 ≤ T.card * 3 := by
  induction U using Finset.strongInductionOn generalizing B with
  | _ U ih =>
    by_cases hj : Joined P.face U B
    · obtain ⟨S,_,hs,hc,ht,_⟩ := spanning hj h ends (fun _ => (0 : ℤ)) (fun _ => neg_zero.symm)
      have hb := dartBound P U h hne B ends
      exact ⟨S,hs,ht,by omega,by omega⟩
    · unfold Joined at hj
      push Not at hj
      obtain ⟨Q,hQ,hcut⟩ := hj
      obtain ⟨x,hx,y,hy,hqx,hqy⟩ : ∃ x ∈ U, ∃ y ∈ U, Q x ∧ ¬Q y := by
        obtain ⟨x,hx,y,hy,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := hcut
        · exact ⟨x,hx,y,hy,h₁,h₂⟩
        · exact ⟨y,hy,x,hx,h₂,h₁⟩
      let A (e : G.edgeSet) := ∃ d, key d = e ∧ Q (P.face d)
      have iffQ (d : G.Dart) (hd : key d ∈ B) : A (key d) ↔ Q (P.face d) := by
        constructor
        · rintro ⟨e,he,hq⟩
          rcases key_eq he with rfl | rfl
          · exact hq
          · exact (hQ d hd).mpr hq
        · exact fun hh => ⟨d,rfl,hh⟩
      let W := U.filter Q
      let Z := U.filter (fun f => ¬ Q f)
      have hxW : x ∈ W := mem_filter.mpr ⟨hx,hqx⟩
      have hyZ : y ∈ Z := mem_filter.mpr ⟨hy,hqy⟩
      have hxZ : x ∉ Z := fun he => (mem_filter.mp he).2 hqx
      have hyW : y ∉ W := fun he => hqy (mem_filter.mp he).2
      have hW : W ⊂ U := (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨y,hy,hyW⟩
      have hZ : Z ⊂ U := (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x,hx,hxZ⟩
      have left (d : G.Dart) (hd : key d ∈ B.filter A) : P.face d ∈ W := by
        obtain ⟨hb,ha⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨ends d hb,(iffQ d hb).mp ha⟩
      have right (d : G.Dart) (hd : key d ∈ B.filter (fun e => ¬ A e)) : P.face d ∈ Z := by
        obtain ⟨hb,ha⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨ends d hb,(iffQ d hb).not.mp ha⟩
      obtain ⟨S,hs,fs,cs,ds⟩ := ih W hW ⟨x,hxW⟩ ⟨y,hyW⟩ _ left
      obtain ⟨T,ht,ft,ct,dt⟩ := ih Z hZ ⟨y,hyZ⟩ ⟨x,hxZ⟩ _ right
      have dis : Disjoint S T := disjoint_left.mpr fun _ e₁ e₂ =>
        (mem_filter.mp (ht e₂)).2 (mem_filter.mp (hs e₁)).2
      have sep (d e : G.Dart) (hd : key d ∈ S) (he : key e ∈ T) : P.face d ≠ P.face e := by
        have h₁ := (mem_filter.mp (left d (hs hd))).2
        have h₂ := (mem_filter.mp (right e (ht he))).2
        exact fun eq => h₂ (eq ▸ h₁)
      have sumU : W.card + Z.card = U.card := card_filter_add_card_filter_not Q
      have sumB := card_filter_add_card_filter_not (s := B) A
      refine ⟨S ∪ T, union_subset (hs.trans (filter_subset _ _)) (ht.trans (filter_subset _ _)),
        combine P fs ft sep, ?_, ?_⟩ <;> rw [card_union_of_disjoint dis] <;> omega

/-- Collapse all vertices of s to one point. Removing a dual forest T
leaves a connected graph, so at least one edge per outside vertex remains. -/
private theorem outside (s : Finset V) (hs : s.Nonempty)
    {T : Finset G.edgeSet} (ht : Forest P.face T) (sub : T ⊆ (inside G s)ᶜ) :
    sᶜ.card + T.card ≤ (inside G s)ᶜ.card := by
  let q : V → Option ↥sᶜ := fun x => if h : x ∈ sᶜ then some ⟨x,h⟩ else none
  have surj : Function.Surjective q := by
    rintro (_|⟨x,hx⟩)
    · obtain ⟨x,hx⟩ := hs
      exact ⟨x, by simp [q,hx]⟩
    · exact ⟨x, by simp only [q,dite_eq_left hx]⟩
  have joined : Joined (fun d : G.Dart => q d.fst) univ ((inside G s)ᶜ \ T) := by
    intro Q hQ x _ y _
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    refine P.primal_complement ht (fun x => Q (q x)) ?_ x y
    intro d hd
    by_cases hin : key d ∈ inside G s
    · obtain ⟨h₁,h₂⟩ := mem_inside.mp hin
      simp [q,h₁,h₂]
    · exact hQ d (mem_sdiff.mpr ⟨mem_compl.mpr hin,hd⟩)
  obtain ⟨S,_,hsS,hc,_,_⟩ := spanning joined ⟨none,mem_univ _⟩ (fun _ _ => mem_univ _)
    (fun _ => (0 : ℤ)) (fun _ => neg_zero.symm)
  rw [card_univ,Fintype.card_option,Fintype.card_coe] at hc
  have h₁ := card_le_card hsS
  have h₂ := card_sdiff_add_card_eq_card sub
  omega

theorem bound [Fintype P.Face] (s : Finset V) (hs : 3 ≤ s.card) (hne : ∃ x : V, x ∉ s) :
    (univ.filter (P.Full s)).card + 5 ≤ 2*s.card := by
  by_cases hf : ∃ f, P.Full s f
  · let U := univ.filter (P.Full s)
    obtain ⟨f,hf⟩ := hf
    obtain ⟨g,hg⟩ := missing P s hne
    have hu : Uᶜ.Nonempty := ⟨g, by simp [U,hg]⟩
    have hn : ∃ i, i ∉ Uᶜ := ⟨f, by simp [U,hf]⟩
    have ends (d : G.Dart) (hd : key d ∈ (inside G s)ᶜ) : P.face d ∈ Uᶜ := by
      exact mem_compl.mpr fun h => (mem_compl.mp hd) (inside_full P (mem_filter.mp h).2)
    obtain ⟨T,hsub,ht,h₁,h₂⟩ := forest P Uᶜ hu hn _ ends
    have h₃ := outside P s (card_pos.mp (by omega)) ht hsub
    have he := P.eulerFaces
    have hp := P.euler
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := P.Face)] at he
    rw [Nat.card_eq_fintype_card (α := V)] at hp
    rw [card_compl] at h₁ h₃
    change U.card + 5 ≤ _
    omega
  · have e : univ.filter (P.Full s) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun f h => hf ⟨f,(mem_filter.mp h).2⟩
    rw [e,card_empty]
    omega

end Counts

/-- A proper set of at least three vertices contains strictly fewer than
twice its size minus four of the triangles of the sphere. -/
theorem full_bound [Finite V] (s : Finset V) (hs : 3 ≤ s.card) (hne : ∃ x : V, x ∉ s) :
    Nat.card {f : P.Face // P.Full s f} + 5 ≤ 2*s.card := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite P.Face
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Counts.bound P s hs hne

end
end PlanarHost.PackingData
