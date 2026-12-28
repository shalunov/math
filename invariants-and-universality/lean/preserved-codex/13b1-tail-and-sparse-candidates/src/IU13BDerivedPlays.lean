import IU13BDerivedSelect

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Safety
variable {p L D E F B C W T V I x y i u e v μ : M.obj}

/-- One internal sequence of seeds and its finite state tests. The
witnesses may change with the play. Only the table W of decisions for
finite views, the state space and its move labels must be shared. -/
def Seeds (M : ZFCModel.{0}) (δ κ W L R p H U V x e u v : M.obj) :=
  ∃ A l J N j B d a C Q, System M δ A κ l J N j B ∧
    M.InfiniteCard l ∧ M.mem l δ ∧ M.mem d l ∧ M.mem κ d ∧
    M.Map a M.omega d ∧ Edges M κ Q ∧
    (∀ i, M.mem i M.omega → M.atPair (M.app j Q) (M.app a i) (M.app a (M.succ i))) ∧
    (∀ i, M.mem i M.omega → ∀ z, View M i i x e u v z →
      Matches M κ W z (M.app B (M.app a i))) ∧
    M.Map C M.omega (M.power κ) ∧
    (∀ i, M.mem i M.omega → M.mem (M.app C i) (M.app B (M.app a i))) ∧
    (∀ y, M.mem y (M.app C M.empty) → y = p) ∧
    ∀ i, M.mem i M.omega → ∀ y z, M.mem y (M.app C i) → M.mem z (M.app C (M.succ i)) →
      M.atPair Q y z → Move M L R x i y z ∧
        (M.mem i e ↔ M.mem z H) ∧ (M.mem i u ↔ M.mem z U) ∧ (M.mem i v ↔ M.mem z V)

theorem play (w : Inaccessible M δ) (k : M.mem κ δ) (o : M.mem M.omega κ)
    (c : Complete M κ W μ) (su : M.sub u e) (sv : M.sub v e)
    (s : Seeds M δ κ W L R p H U V x e u v)
    (t : ∀ z, M.mem z T ↔ Shape M M.omega z False)
    (f : M.Map F T (M.power κ)) (large : ∀ z, M.mem z T → M.atPair μ z (M.app F z)) :
    ∃ b, Path M κ L R p x b ∧ Tracks M H U V b e u v ∧
      ∀ i, M.mem i M.omega → ∀ z, View M i i x e u v z → M.mem (M.app b i) (M.app F z) := by
  obtain ⟨A,l,J,N,j,B,d,a,C,Q,system,li,i₀,d₀,kd,m,edges,next,same,cells,big,first,step⟩ := s
  obtain ⟨_,h,q,_,_,rows,_⟩ := id system
  have ma : M.Map a M.omega (M.app j κ) :=
    ⟨m.1,fun i hi => ⟨h.elem.map_trans h.target h.point h.ord.1 _ q _
      (li.1.1.1 _ d₀ _ (m.2 _ hi).1),(m.2 _ hi).2⟩⟩
  obtain ⟨g,mg,rule⟩ := weighted h rows ma c su sv same t f large cells big
  obtain ⟨Y,r⟩ := M.relate M.omega (M.power (M.power κ)) (push B (M.env a))
    (fun r => ∃ z, M.atPair (r 3) (r 0) z ∧ M.atPair (r 2) z (r 1)) (by int16410)
  change M.Rel M.omega (M.power (M.power κ)) Y
    (fun i y => ∃ z, M.atPair a i z ∧ M.atPair B z y) at r
  obtain ⟨S,_,v₀⟩ := select r (fun i hi =>
    ⟨_,(rows.1.2 _ (ma.2 _ hi).1).1,_,(ma.2 _ hi).2,(rows.1.2 _ (ma.2 _ hi).1).2⟩)
  have row (i) (hi : M.mem i M.omega) : M.app S i = M.app B (M.app a i) := by
    obtain ⟨z,r₀,a₀⟩ := v₀ i hi
    rw [map_at ma r₀,map_at rows.1 a₀]
  have conv := convergence w k o system li i₀ d₀ kd edges m next row
  obtain ⟨b,mb,vb⟩ := conv g mg (fun i hi => by rw [row _ hi]; exact (rule _ hi).1)
  have loc (i) (hi : M.mem i M.omega) := (rule _ hi).2.1 _ (vb i hi).1
  have win (i) (hi : M.mem i M.omega) := step i hi _ _ (loc i hi)
    (loc _ (M.laws.infinity.1.2 _ hi)) (vb _ hi).2
  exact ⟨b,⟨mb,first _ (loc _ M.laws.infinity.1.1),fun i hi => (win i hi).1⟩,
    fun i hi => (win i hi).2, fun i hi z hz => (rule _ hi).2.2 _ hz _ (vb _ hi).1⟩

end IU13B1.Derived
