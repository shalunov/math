import IU13BProjectionTails

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}


theorem widen (m : M.Map f n X) (s : M.sub X Y) : M.Map f n Y :=
  ⟨m.1,fun _ k => ⟨s _ (m.2 _ k).1,(m.2 _ k).2⟩⟩

theorem slice (s : M.sub X κ) (b : M.sub X B) (y : M.sub X Y)
    (t : ∀ f, M.mem f T ↔ M.Map f n κ)
    (c : ∀ x, M.mem x B → ∀ p, M.mem p T → M.Map p n x →
      (Last M n κ R p x ↔ M.mem p S)) (k : Rising M f (M.succ n) X) :
    ∃ p, Rising M p n Y ∧ (M.mem f R ↔ M.mem p S) := by
  obtain ⟨p,m,u⟩ := Wadge.restrict_map k.1
    (show M.sub n (M.succ n) from fun _ z => (M.mem_succ _ _).mpr (.inl z))
  have z := k.1.2 _ ((M.mem_succ n n).mpr (.inr rfl))
  have r : M.Map p n (M.app f n) :=
    ⟨m.1,fun _ l => ⟨k.2 _ _ _ _ (u _ (m.2 _ l).2) z.2 l,(m.2 _ l).2⟩⟩
  refine ⟨p,⟨widen m y,fun _ _ _ _ h j => k.2 _ _ _ _ (u _ h) (u _ j)⟩,
    Iff.trans ?_ (c _ (b _ z.1) p ((t _).mpr (widen m s)) r)⟩
  constructor
  · exact fun a => ⟨f,_,rfl,a,widen k.1 s,u,z.2⟩
  rintro ⟨q,_,rfl,j,a,d,e⟩
  have eq : q = f := by
    apply Wadge.map_eq a (widen k.1 s)
    intro i h
    rcases (M.mem_succ _ _).mp h with w|rfl
    · exact (map_at a (d _ (m.2 _ w).2)).trans (map_at k.1 (u _ (m.2 _ w).2)).symm
    exact map_at a e
  exact eq ▸ j

theorem next_length (d : M.Ordinal κ) (u : Ultra M κ μ) (o : Normal M κ μ)
    (i : M.mem n κ) (l : Ramsey M n μ) : Ramsey M (M.succ n) μ := by
  intro R
  obtain ⟨T,t⟩ := M.map_space n κ
  obtain ⟨B,S,b,c⟩ := tails d u o i T R
  obtain ⟨Y,y,k⟩ := l S
  obtain ⟨X,x,p,q⟩ := u.inter _ _ b y
  refine ⟨X,x,?_⟩
  intro f g v w
  obtain ⟨r,a,e⟩ := slice (u.sets _ x) p q t c v
  obtain ⟨s,z,h⟩ := slice (u.sets _ x) p q t c w
  exact e.trans ((k _ _ a z).trans h.symm)

theorem ramsey (d : M.Ordinal κ) (u : Ultra M κ μ) (o : Normal M κ μ)
    (w : M.mem M.omega κ) : ∀ n, M.mem n M.omega → Ramsey M n μ := by
  apply M.induct (M.env μ) (fun s => Ramsey M (s 0) (s 1))
  · unfold Ramsey Solid Rising
    sets16410
  · intro R
    obtain ⟨X,x⟩ := u.nonempty
    refine ⟨X,x,?_⟩
    intro f g a b
    exact (Wadge.map_eq a.1 b.1 (fun _ l => (M.laws.empty_spec _ l).elim)) ▸ Iff.rfl
  intro n h l
  exact next_length d u o (d.1 _ w _ h) l

end IU13B1.Projection
