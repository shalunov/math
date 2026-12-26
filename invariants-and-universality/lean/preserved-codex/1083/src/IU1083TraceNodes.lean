import IU1083InternalReals

/-! Local witness graphs for the agreement of the internal interpretation
on the actual reals of M. The witnesses are ordinary ground sets. -/
noncomputable section
namespace IU1083.FO.GroundTrace
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text Streams IU1082.Square
variable {M F G A X U x y : Z} {n : ℕ}

def Atom (M X x y : Z) := ∀ z ∈ M, z ∈ y ↔ z ∈ X ∧ x ∈ z
def Neg (M X x y : Z) := ∀ z ∈ M, z ∈ y ↔ z ∈ X ∧ z ∉ x
def Join (M F A U y : Z) := Boundary.Seq M U ∧
  (∀ i ∈ M, Number i → ∃ a ∈ M, ∃ v ∈ M, pair i a ∈ A ∧ pair i v ∈ U ∧ pair a v ∈ F) ∧
  ∀ z ∈ M, z ∈ y ↔ ∃ i ∈ M, Number i ∧ ∃ v ∈ M, pair i v ∈ U ∧ z ∈ v

def Node (M X F x y : Z) :=
  (Number x ∧ Atom M X x y) ∨
  (∃ a ∈ M, x = pair (nat 0) a ∧ ∃ v ∈ M, pair a v ∈ F ∧ Neg M X v y) ∨
  (∃ g ∈ M, x = pair (nat 1) g ∧ ∃ u ∈ M, Join M F g u y)

def Valid (M X F : Z) := ∀ z ∈ F, ∃ x ∈ M, ∃ y ∈ M, z = pair x y ∧ Node M X F x y

theorem join_def (F A U y : Fin n) :
    Represented (fun M e => Join M (e F) (e A) (e U) (e y)) := by
  unfold Join
  apply both
  · apply Boundary.seq_def
  apply both
  · apply every
    apply arr
    · apply number_def
    apply Represented.some
    apply Represented.some
    apply both
    · apply pairMem
    apply both <;> apply pairMem
  apply every
  apply equiv
  · apply member
  apply Represented.some
  apply both
  · apply number_def
  apply Represented.some
  apply both
  · apply pairMem
  · apply member

theorem node_def (X F x y : Fin n) :
    Represented (fun M e => Node M (e X) (e F) (e x) (e y)) := by
  unfold Node Atom Neg
  apply either
  · apply both
    · apply number_def
    apply every
    apply equiv
    · apply member
    apply both <;> apply member
  apply either
  · apply Represented.some
    apply both
    · apply Boundary.flag_def false
    apply Represented.some
    apply both
    · apply pairMem
    apply every
    apply equiv
    · apply member
    apply both
    · apply member
    apply no
    apply member
  apply Represented.some
  apply both
  · apply Boundary.flag_def true
  apply Represented.some
  apply join_def

theorem valid_def (X F : Fin n) : Represented (fun M e => Valid M (e X) (e F)) := by
  unfold Valid
  apply allIn
  apply Represented.some
  apply Represented.some
  apply both
  · apply pairEq
  · apply node_def

theorem widen (s : F ⊆ G) (h : Node M X F x y) : Node M X G x y := by
  rcases h with h|⟨a,ha,e,v,hv,p,k⟩|⟨a,ha,e,u,hu,t,p,k⟩
  · exact .inl h
  · exact .inr (.inl ⟨a,ha,e,v,hv,s p,k⟩)
  · refine .inr (.inr ⟨a,ha,e,u,hu,t,?_,k⟩)
    intro i hi l
    obtain ⟨z,hz,v,hv,w,r,q⟩ := p i hi l
    exact ⟨_,hz,_,hv,w,r,s q⟩

theorem at_edge (h : Valid M X F) (e : pair x y ∈ F) : Node M X F x y ∧ y ∈ M := by
  obtain ⟨a,_,b,hb,t,k⟩ := h _ e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp t
  exact ⟨k,hb⟩

theorem sep_exact (b : Basic M) (hx : X ∈ M) (hy : y ∈ M) (p : Z → Prop)
    (h : ∀ z ∈ M, z ∈ y ↔ z ∈ X ∧ p z) : y = X.sep p := by
  apply ZFSet.ext
  intro z
  rw [mem_sep]
  exact ⟨fun t => (h z (b.trans.mem_trans t hy)).mp t,
    fun t => (h z (b.trans.mem_trans t.1 hx)).mpr t⟩

theorem joined (b : Basic M) (hy : y ∈ M) (h : Join M F A U y) :
    ∃ u : ℕ → Z, (∀ n, ∃ t, pair (nat n) t ∈ A ∧ pair t (u n) ∈ F) ∧
      y = sUnion (ZFSet.range u) := by
  obtain ⟨s,p,k⟩ := h
  choose a ha u hu d using fun i => p _ (natural b i) ⟨i,rfl⟩
  obtain rfl := Boundary.graph_of_seq s hu (fun i => (d i).2.1)
  refine ⟨u,fun i => ⟨a i,(d i).1,(d i).2.2⟩,?_⟩
  apply ZFSet.ext
  intro z
  rw [mem_sUnion]
  constructor
  · intro hz
    obtain ⟨_,_,⟨i,rfl⟩,v,_,t,e⟩ := (k z (b.trans.mem_trans hz hy)).mp hz
    exact ⟨v,mem_range.mpr ⟨i,(mem_graph _ _ _).mp t⟩,e⟩
  · rintro ⟨v,hv,hz⟩
    obtain ⟨i,rfl⟩ := mem_range.mp hv
    exact (k z (b.trans.mem_trans hz (hu i))).mpr ⟨_,natural b i,⟨i,rfl⟩,_,hu i,
      (mem_graph _ _ _).mpr rfl,hz⟩

theorem correct (b : Basic M) (h : Valid M (reals M) F) : TraceGraph M F where
  atom i y e := by
    obtain ⟨k,hy⟩ := at_edge h e
    rcases k with k|⟨_,_,p,_⟩|⟨_,_,p,_⟩
    · exact sep_exact b (domain_mem b) hy _ k.2
    · exact (Boundary.no_pair _ _ _ p).elim
    · exact (Boundary.no_pair _ _ _ p).elim
  neg x y e := by
    obtain ⟨k,hy⟩ := at_edge h e
    rcases k with ⟨⟨_,p⟩,_⟩|⟨a,_,p,v,_,t,f⟩|⟨_,_,p,_⟩
    · exact (Boundary.no_pair _ _ _ p).elim
    · rw [(pair_inj.mp p).2]
      exact ⟨v,t,sep_exact b (domain_mem b) hy _ f⟩
    · exact (Nat.zero_ne_one (nat_injective (pair_inj.mp p).1)).elim
  join a y e := by
    obtain ⟨k,hy⟩ := at_edge h e
    rcases k with ⟨⟨_,p⟩,_⟩|⟨_,_,p,_⟩|⟨_,_,p,_,_,t⟩
    · exact (Boundary.no_pair _ _ _ p).elim
    · exact (Nat.one_ne_zero (nat_injective (pair_inj.mp p).1)).elim
    · rw [(pair_inj.mp p).2]
      exact joined b hy t

end IU1083.FO.GroundTrace
