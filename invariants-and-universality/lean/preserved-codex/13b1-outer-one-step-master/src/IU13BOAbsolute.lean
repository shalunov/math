import IU13BOUnion

/-! Well-foundedness transfer for the same relation on the same words.
Only an actual internal chain is used to construct a ground path. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {a : Assignment} {e : Search.Enum} {v : ℕ → Second} {T Y : Z} {k : ℕ} {s : Stem}
variable {R : Z}

theorem decode_chain (tr : Tree a e v T) {c : ℕ → Z} (l : Chain T R c)
    {n : ℕ → ℕ} {w : ∀ i, Fin (n i) → Z}
    (eq : ∀ i, c (i+2) = node s k (n i) (w i)) (d : ∀ i, i < n i)
    (inc : ∀ i j, i ≤ j → tab (n i) (w i) ⊆ tab (n j) (w j)) :
    Branch T s k (fun i => w i ⟨i,d i⟩) := by
  intro i
  have h : node s k (n i) (w i) ∈ T := (eq i) ▸ l.1 (i+2)
  have le := (d i).le
  have u : (fun j : Fin i => w j.val ⟨j.val,d j.val⟩) = w i ∘ Fin.castLE le := by
    funext j
    apply (tab_at (w i) (Fin.castLE le j) _).mp
    exact inc j.val i j.isLt.le ((tab_at (w j.val) ⟨j.val,d j.val⟩ _).mpr rfl)
  rw [u]
  exact truncate tr h le

theorem old_of_chain (sep : Separates g.M) (rep : Replaces g.M)
    (mt : T ∈ g.M) (tr : Tree a e v T) (edge : Edges T R)
    (c : ℕ → Z) (mc : seqCode c ∈ g.M) (l : Chain T R c) : OldPath g.M T := by
  obtain ⟨s,k,n,w,eq,m,d,inc⟩ := sequence_words tr edge l
  have mc' := tail_mem sep rep mt mc l.1
  have mc'' := tail_mem sep rep mt mc' (fun i => l.1 (i+1))
  have mu := union_mem sep mc'' eq m d
  exact (old_path_iff sep rep tr).mpr ⟨s,k,_,mu,decode_chain tr l eq d inc⟩

theorem rank_tree (sep : Separates g.M) (rep : Replaces g.M)
    (mt : T ∈ g.M) (tr : Tree a e v T) (h : ¬ OldPath g.M T) :
    ∃ R ∈ g.M, Edges T R ∧ ∃ F ∈ g.M, Ranking g.M T R F := by
  obtain ⟨R,mr,edge⟩ := edges_mem sep mt
  exact ⟨R,mr,edge,ranking_mem sep rep mt mr fun c mc l =>
    h (old_of_chain sep rep mt tr edge c mc l)⟩

theorem path_absolute (sep : Separates g.M) (rep : Replaces g.M)
    (mt : T ∈ g.M) (tr : Tree a e v T) :
    (∃ u, Path T u) ↔ OldPath g.M T := by
  constructor
  · rintro ⟨u,p⟩
    by_contra h
    obtain ⟨R,_,edge,F,_,r⟩ := rank_tree sep rep mt tr h
    obtain ⟨c,k⟩ := path_chain edge tr p
    exact no_chain g.P r c k
  · exact fun ⟨u,_,p⟩ => ⟨u,p⟩

theorem bad_absolute (sep : Separates g.M) (rep : Replaces g.M)
    (mt : T ∈ g.M) (tr : Tree a e v T) (l : Inputs g a e v)
    (eq : range (sndCode ∘ v) = Y) :
    Bad a v ↔ ¬ Safe g.M a Y :=
  (bad_iff_path l.lists tr l.cover).trans
    ((path_absolute sep rep mt tr).trans (old_path_exact l sep rep tr eq))

theorem escape_false (sep : Separates g.M) (rep : Replaces g.M)
    (mt : T ∈ g.M) (tr : Tree a e v T) (en : Lists e a)
    (cv : ∀ i, Dom a (v i)) (h : ¬ OldPath g.M T) : ¬ Escape g.M v a := by
  rintro ⟨L,r,b,no,_⟩
  exact h ((path_absolute sep rep mt tr).mp ((bad_iff_path en tr cv).mp ⟨L,r,b,no⟩))

end IU13B.Outer
