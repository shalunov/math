import IU13BSecondCover

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

open IU16410.ZFCModel.Bank13B2 Projective
variable {D : Stock M} {f t J : M.obj} {m : M.Map f (C M) (C M)}
  {e : Inclusion M E} {R Z₁ : E.obj}

theorem pull_pair {a b : E.obj} (eq : e.j x = E.ordered a b) :
    ∃ u v, e.j u = a ∧ e.j v = b ∧ x = M.ordered u v := by
  have m : E.mem (E.pair a b) (e.j x) := by rw [eq]; exact (E.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨q,_,w⟩ := (e.members _ _).mp m
  have u : E.mem a (e.j q) := by rw [w]; exact (E.laws.pair_spec _ _ _).mpr (.inl rfl)
  have v : E.mem b (e.j q) := by rw [w]; exact (E.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨c,_,rfl⟩ := (e.members _ _).mp u
  obtain ⟨d,_,rfl⟩ := (e.members _ _).mp v
  exact ⟨c,d,rfl,rfl,e.inj _ _ (eq.trans (e.ordered _ _).symm)⟩

theorem pull_real (u : real E (e.j x)) : real M x := by
  apply (M.laws.power_spec _ _).mpr
  intro i hi
  have a := (E.laws.power_spec _ _).mp u _ ((e.mem _ _).mpr hi)
  rwa [←e.natural,e.mem] at a

theorem eventual_up (u : Eventually M M.omega x) : Eventually E E.omega (e.j x) := by
  obtain ⟨n,hn,w⟩ := (fixed_tapes M x).mp u
  refine (fixed_tapes E _).mpr ⟨e.j n,by rw [←e.natural,e.mem]; exact hn,?_⟩
  intro i hi d
  rw [←e.natural] at hi
  obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hi
  rw [e.mem,e.mem]
  exact w _ ha (fun t => d ((e.mem _ _).mpr t))

theorem pull_product (p : M.Product (C M) (C M) A) (q : E.Product (C E) (C E) Z₁)
    (t : E.mem (e.j x) Z₁) : M.mem x A := by
  obtain ⟨_,_,ha,hb,eq⟩ := (q _).mp t
  obtain ⟨u,v,rfl,rfl,rfl⟩ := pull_pair eq
  exact (p _).mpr ⟨u,v,pull_real ha,pull_real hb,rfl⟩

theorem pull_map (p : M.Product (C M) (C M) A) (q : E.Product (C E) (C E) Z₁)
    (card : e.j M.omegaOne = E.omegaOne) (v : E.Map (e.j P) E.omegaOne Z₁) :
    M.Map P M.omegaOne A := by
  rw [←card] at v
  have t : M.Rel M.omegaOne A P (M.atPair P) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro z hz
    obtain ⟨i,hi,w⟩ := v.1 _ ((e.mem _ _).mpr hz)
    have y := (v.2 _ hi).1
    obtain ⟨u,k,rfl,b,rfl⟩ := pull_pair w
    exact ⟨_,_,(e.mem _ _).mp hi,pull_product p q (by rw [b]; exact y),rfl⟩
  refine (t.map ?_).1
  intro i hi
  obtain ⟨l,r⟩ := v.2 _ ((e.mem _ _).mpr hi)
  obtain ⟨z,_,b⟩ := (e.members _ _).mp r
  obtain ⟨u,k,a,g,w⟩ := pull_pair b
  have t' : M.atPair P i k := (e.graph _ _ _).mp (by rw [g]; exact r)
  refine ⟨k,pull_product p q (by rw [g]; exact l),t',?_⟩
  intro j _ h
  exact e.inj _ _ ((map_at v ((e.graph _ _ _).mpr h)).symm.trans g.symm)

theorem pull_prescriptions (card : e.j M.omegaOne = E.omegaOne)
    (a : Prescriptions E (e.j P)) : Prescriptions M P := by
  obtain ⟨A,p⟩ := M.cartesian (C M) (C M)
  obtain ⟨Z,q,v⟩ := a.map
  have u (i x y) (m : Entry M P i x y) : Entry E (e.j P) (e.j i) (e.j x) (e.j y) := by
    unfold Entry
    rw [←e.ordered,e.graph]
    exact m
  exact ⟨⟨A,p,pull_map p q card v⟩,
    fun _ _ _ m z => a.free _ _ _ (u _ _ _ m) (eventual_up z),
    fun _ _ _ _ _ h k => e.inj _ _ (a.distinct _ _ _ _ _ (u _ _ _ h) (u _ _ _ k))⟩

end IU13B.ModelBT.Wadge.Rank.Successor
