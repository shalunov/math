import IU1083CoverTest

/-! A certificate is carried by an actual set of triples in M.
The relation below is local and positive in that set. -/
noncomputable section
namespace IU1083.FO.Boundary
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text IU1083.Bracket Counts
variable {M F G x L U : Z} {n : ℕ}

def edge (x L U : Z) := pair x (pair L U)

def Branch (M F g l u U : Z) :=
  ∀ i ∈ M, Number i → ∃ x ∈ M, ∃ a ∈ M, ∃ b ∈ M, pair i x ∈ g ∧ pair i a ∈ l ∧
    pair i b ∈ u ∧ edge x a b ∈ F ∧ Inside M b U

def UnionNode (M F g L U : Z) :=
  ∃ l ∈ M, ∃ u ∈ M, Seq M l ∧ Seq M u ∧ Branch M F g l u U ∧
    ∃ k ∈ M, Number k ∧ Inner M l k L

def Node (M F x L U : Z) :=
  (Number x ∧ Leaf M x L U) ∨
  (∃ y ∈ M, x = pair (nat 0) y ∧ edge y U L ∈ F) ∨
  (∃ g ∈ M, x = pair (nat 1) g ∧ UnionNode M F g L U)

def Valid (M F : Z) := ∀ z ∈ F, ∃ x ∈ M, ∃ L ∈ M, ∃ U ∈ M,
    z = edge x L U ∧ Node M F x L U

def Good (M x L U : Z) := ∃ F ∈ M, Valid M F ∧ edge x L U ∈ F

theorem edge_def (z x l u : Fin n) :
    Represented (fun _ e => e z = edge (e x) (e l) (e u)) := by
  have h : Represented (fun M e => ∃ v ∈ M, v = pair (e l) (e u) ∧ e z = pair (e x) v) := by
    apply Represented.some
    apply both <;> apply pairEq
  exact h.change fun _ b _ he => ⟨fun ⟨_,_,rfl,t⟩ => t,fun t => ⟨_,b.pair (he l) (he u),rfl,t⟩⟩

theorem edge_mem_def (x l u f : Fin n) :
    Represented (fun _ e => edge (e x) (e l) (e u) ∈ e f) := by
  have h : Represented (fun _ e => ∃ z ∈ e f, z = edge (e x) (e l) (e u)) := by
    apply existsIn
    apply edge_def
  exact h.change (by simp)

theorem branch_def (F g l u U : Fin n) :
    Represented (fun M e => Branch M (e F) (e g) (e l) (e u) (e U)) := by
  unfold Branch
  apply every
  apply arr
  · apply number_def
  apply Represented.some
  apply Represented.some
  apply Represented.some
  apply both
  · apply pairMem
  apply both
  · apply pairMem
  apply both
  · apply pairMem
  apply both
  · apply edge_mem_def
  · apply inside_def

theorem union_def (F g L U : Fin n) :
    Represented (fun M e => UnionNode M (e F) (e g) (e L) (e U)) := by
  unfold UnionNode
  apply Represented.some
  apply Represented.some
  apply both
  · apply seq_def
  apply both
  · apply seq_def
  apply both
  · apply branch_def
  apply Represented.some
  apply both
  · apply number_def
  · apply inner_def

theorem flag_def (c : Bool) (x y : Fin n) :
    Represented (fun _ e => e x = pair (nat (Encodable.encode c)) (e y)) := by
  have h : Represented (fun M e => ∃ z ∈ M, z = nat (Encodable.encode c) ∧ e x = pair z (e y)) := by
    apply Represented.some
    apply both
    · apply code_def
    · apply pairEq
  exact h.change fun _ b _ _ => ⟨fun ⟨_,_,rfl,t⟩ => t,fun t => ⟨_,natural b _,rfl,t⟩⟩

theorem node_def (F x L U : Fin n) :
    Represented (fun M e => Node M (e F) (e x) (e L) (e U)) := by
  unfold Node
  apply either
  · apply both
    · apply number_def
    · apply leaf_def
  apply either
  · apply Represented.some
    apply both
    · apply flag_def false
    · apply edge_mem_def
  apply Represented.some
  apply both
  · apply flag_def true
  · apply union_def

theorem valid_def (F : Fin n) : Represented (fun M e => Valid M (e F)) := by
  unfold Valid
  apply allIn
  apply Represented.some
  apply Represented.some
  apply Represented.some
  apply both
  · apply edge_def
  · apply node_def

theorem good_def (x L U : Fin n) : Represented (fun M e => Good M (e x) (e L) (e U)) := by
  unfold Good
  apply Represented.some
  apply both
  · apply valid_def
  · apply edge_mem_def

theorem widen (s : F ⊆ G) (h : Node M F x L U) : Node M G x L U := by
  rcases h with h|⟨y,hy,e,t⟩|⟨g,hg,e,l,hl,u,hu,f,k,p,j⟩
  · exact .inl h
  · exact .inr (.inl ⟨y,hy,e,s t⟩)
  · refine .inr (.inr ⟨g,hg,e,l,hl,u,hu,f,k,?_,j⟩)
    intro i hi t
    obtain ⟨z,hz,a,ha,b,hb,v,w,d,r,y⟩ := p i hi t
    exact ⟨z,hz,a,ha,b,hb,v,w,d,s r,y⟩

theorem extend (B : Basic M) (hf : F ∈ M) (h : Valid M F)
    (hx : x ∈ M) (hl : L ∈ M) (hu : U ∈ M) (k : Node M F x L U) : Good M x L U := by
  have g := Numbers.append B (B.pair hx (B.pair hl hu)) hf
  have s : F ⊆ insert (edge x L U) F := fun _ t => mem_insert_of_mem _ t
  refine ⟨_,g,?_,mem_insert _ _⟩
  intro z hz
  rcases mem_insert_iff.mp hz with rfl|p
  · exact ⟨_,hx,_,hl,_,hu,rfl,widen s k⟩
  obtain ⟨a,ha,l,hL,u,hU,r,t⟩ := h _ p
  exact ⟨a,ha,l,hL,u,hU,r,widen s t⟩

theorem complement (B : Basic M) (hx : x ∈ M) (hl : L ∈ M) (hu : U ∈ M)
    (h : Good M x L U) : Good M (pair (nat 0) x) U L := by
  obtain ⟨F,hf,t,k⟩ := h
  exact extend B hf t (B.pair (natural B 0) hx) hu hl (.inr (.inl ⟨_,hx,rfl,k⟩))

theorem no_pair (i : ℕ) (x y : Z) : nat i ≠ pair x y := by
  intro h
  have o : (pair x y).IsOrdinal := h ▸ (isOrdinal_toZFSet (i : Ordinal.{0}))
  have hx := o.mem_trans (mem_singleton.mpr rfl : x ∈ ({x} : Z))
    (mem_insert _ _ : ({x} : Z) ∈ pair x y)
  rcases mem_pair.mp hx with e|e
  · have q : x ∈ ({x} : Z) := mem_singleton.mpr rfl
    exact mem_irrefl x (by rwa [← e] at q)
  · have q : x ∈ ({x,y} : Z) := mem_insert _ _
    exact mem_irrefl x (by rwa [← e] at q)

theorem sound_at (b : Basic M) (h : Valid M F) (a : Code)
    (e : edge a.raw L U ∈ F) : Cert M a L U := by
  induction a generalizing L U with
  | bit i =>
    obtain ⟨x,_,l,_,u,_,p,k⟩ := h _ e
    obtain ⟨rfl,pp⟩ := pair_inj.mp p
    obtain ⟨pl,pu⟩ := pair_inj.mp pp
    subst l u
    rcases k with k|⟨_,_,v,_⟩|⟨_,_,v,_⟩
    · exact .bit _ _ _ ((leaf_iff b i).mp k.2)
    · exact (no_pair _ _ _ v).elim
    · exact (no_pair _ _ _ v).elim
  | neg a ih =>
    obtain ⟨x,_,l,_,u,_,p,k⟩ := h _ e
    obtain ⟨rfl,pp⟩ := pair_inj.mp p
    obtain ⟨pl,pu⟩ := pair_inj.mp pp
    subst l u
    rcases k with ⟨⟨_,v⟩,_⟩|⟨_,_,v,k⟩|⟨_,_,v,_⟩
    · exact (no_pair _ _ _ v).elim
    · rw [← (pair_inj.mp v).2] at k
      exact .neg (ih k)
    · exact (Nat.zero_ne_one (nat_injective (pair_inj.mp v).1)).elim
  | join a ih =>
    obtain ⟨x,_,l,_,u,_,p,k⟩ := h _ e
    obtain ⟨rfl,pp⟩ := pair_inj.mp p
    obtain ⟨pl,pu⟩ := pair_inj.mp pp
    subst l u
    rcases k with ⟨⟨_,v⟩,_⟩|⟨_,_,v,_⟩|⟨g,_,v,l,hl,u,hu,s,t,r,_,_,⟨n,rfl⟩,q⟩
    · exact (no_pair _ _ _ v).elim
    · exact (Nat.one_ne_zero (nat_injective (pair_inj.mp v).1)).elim
    rw [← (pair_inj.mp v).2] at r
    have one (i : ℕ) : ∃ x y, x ∈ M ∧ y ∈ M ∧ pair (nat i) x ∈ l ∧ pair (nat i) y ∈ u ∧
        edge (a i).raw x y ∈ F ∧ Inside M y U := by
      obtain ⟨w,_,x,hx,y,hy,d,f,k,j,m⟩ := r _ (natural b i) ⟨i,rfl⟩
      rw [← (mem_graph _ _ _).mp d] at j
      exact ⟨x,y,hx,hy,f,k,j,m⟩
    choose v w p using one
    obtain rfl := graph_of_seq (s := v) s (fun i => (p i).1) (fun i => (p i).2.2.1)
    obtain rfl := graph_of_seq (s := w) t (fun i => (p i).2.1) (fun i => (p i).2.2.2.1)
    exact .join v w n hl hu (fun i => ih i (p i).2.2.2.2.1)
      (fun i => (inside_iff b).mp (p i).2.2.2.2.2) ((inner_iff b hl n).mp q)

theorem sound (b : Basic M) (a : Code) (e : Good M a.raw L U) : Cert M a L U := by
  obtain ⟨_,_,h,k⟩ := e
  exact sound_at b h a k

end IU1083.FO.Boundary
