import TreeHistories
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

theorem cut_map (g : V.Map f A B) (s : V.sub X A) :
    ∃ u, V.Map u X B ∧ V.sub u f := by
  obtain ⟨u,t⟩ := V.cut f (V.env X)
    (fun e => ∃ i v, e 0 = V.ordered i v ∧ V.mem i (e 1)) (by int16410)
  have j : V.sub u f := fun _ h => ((t _).mp h).1
  have app (i) (x : V.mem i X) : V.atPair u i (V.app f i) :=
    (t _).mpr ⟨(g.2 i (s _ x)).2,i,_,rfl,x⟩
  have eq (i) (x : V.mem i X) :=
    V.laws.application _ _ _ (app i x) (fun _ y => (map_at g (j _ y)).symm)
  refine ⟨u,⟨?_,?_⟩,j⟩
  · intro z h
    obtain ⟨e,i,v,rfl,x⟩ := (t z).mp h
    exact ⟨_,x,congrArg (V.ordered i) ((eq _ x).trans (map_at g e)).symm⟩
  intro i x
  rw [eq _ x]
  exact ⟨(g.2 _ (s _ x)).1,app _ x⟩

theorem trim (g : V.Map f A B) (h : V.Map u X B) (s : V.sub u f)
    (i₀ : V.mem i X) : V.app f i = V.app u i :=
  map_at g (s _ (h.2 _ i₀).2)

theorem part (g : V.Map f A B) (h : V.Map u X B) (s : V.sub u f)
    (k : V.Map v Y B) (r : V.sub v f) (x : V.sub X Y) : V.sub u v := by
  intro z m
  obtain ⟨i,b,rfl⟩ := h.1 _ m
  rw [← trim g h s b,trim g k r (x _ b)]
  exact (k.2 _ (x _ b)).2

theorem truncation (b : Branch V T E f) (i₀ : V.mem i V.omega) :
    ∃ u, History V T E i u ∧ V.sub u f := by
  obtain ⟨_,m,l⟩ := cut_map b.1 (small (V.laws.infinity.1.2 _ i₀))
  refine ⟨_,⟨i₀,m,?_⟩,l⟩
  intro j h
  rw [← trim b.1 m l (inc_mem h),← trim b.1 m l (earlier i₀ h)]
  exact b.2 _ (small i₀ _ h)

theorem predecessor (t : Trie V T E Y L) (h : History V T E (V.succ n) f) :
    ∃ u, V.atPair L (V.ordered n u) (V.ordered (V.succ n) f) ∧
      ∀ z, V.atPair L z (V.ordered (V.succ n) f) → z = V.ordered n u := by
  have n₀ := small h.1 _ (end_mem V n)
  obtain ⟨u,m,l⟩ := cut_map h.2.1 (X := V.succ n) (fun _ e => inc_mem e)
  have e : History V T E n u := by
    refine ⟨n₀,m,?_⟩
    intro j a
    rw [← trim h.2.1 m l (inc_mem a),← trim h.2.1 m l (earlier n₀ a)]
    exact h.2.2 _ (inc_mem a)
  refine ⟨u,(t.edges.2 _ _ ((path_iff t).mpr e) ((path_iff t).mpr h)).mpr
    ⟨_,_,_,_,rfl,rfl,rfl,l⟩,?_⟩
  intro z k
  obtain ⟨_,_,b,_,w⟩ := t.edges.1 _ k
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
  obtain ⟨i,v,_,_,rfl,j,rfl,x⟩ := (t.edges.2 _ _ b ((path_iff t).mpr h)).mp k
  obtain ⟨j₀,rfl⟩ := ordered_inj (M := V) j
  have a := (path_iff t).mp b
  have eq : n = i := by
    rcases V.omega_ord.2.2 n i n₀ a.1 with r|r|r
    · exact r
    · have m := end_mem V i
      rw [← j₀] at m
      exact (not_self (join a.1 r _ m)).elim
    have m := end_mem V n
    rw [j₀] at m
    exact (not_self (join n₀ r _ m)).elim
  subst i
  exact congrArg (V.ordered n) (V.map_ext a.2.1 m fun _ y =>
    (trim h.2.1 a.2.1 x y).symm.trans (trim h.2.1 m l y))

end IU13B2.Dyadic.InternalTree
