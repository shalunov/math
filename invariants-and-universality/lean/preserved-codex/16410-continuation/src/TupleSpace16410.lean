import DiagramChannels16410
/-! The restricted direct product has only internally finite support.
Its size is bounded by the cardinal of the index and coordinate sets. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Stage
open ZFCModel
variable {M : ZFCModel.{0}} {x y i j k : M.obj}

theorem both_in (M : ZFCModel.{0}) (X Y : M.obj) :
    M.sub X (M.sUnion (M.pair X Y)) ∧ M.sub Y (M.sUnion (M.pair X Y)) :=
  ⟨fun _ h => (M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩,
    fun _ h => (M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩⟩

namespace Family
variable (D : Family M)
def Good (x : M.obj) :=
  M.Map x D.I D.A ∧ (∀ p, M.mem p D.I → M.mem (M.ev x p) (dom M p)) ∧
  ∃ F, FiniteSet M F ∧ ∀ p, M.mem p D.I → ¬M.mem p F → M.ev x p = unit M p

theorem unique (a : D.Good x) (b : D.Good y)
    (e : ∀ p, M.mem p D.I → M.ev x p=M.ev y p) : x=y := by
  apply M.map_ext a.1 b.1
  intro p h
  rw [←ev_map a.1 h,←ev_map b.1 h,e p h]

theorem value (f : M.obj → M.obj) (d : DF (singleC M) f)
    (h : ∀ p, M.mem p D.I → M.mem (f p) (dom M p))
    {F} (u : FiniteSet M F) (e : ∀ p, M.mem p D.I → ¬M.mem p F → f p = unit M p) :
    ∃ x, D.Good x ∧ ∀ p, M.mem p D.I → M.ev x p=f p := by
  obtain ⟨x,a,v⟩ := M.func D.I D.A f d (fun p m => D.bound p m _ (h p m))
  refine ⟨x,⟨a,?_,F,u,?_⟩,v⟩
  · intro p m
    rw [v _ m]
    exact h p m
  · exact fun p m t => (v p m).trans (e p m t)

theorem support_pair (a : D.Good x) (b : D.Good y) :
    ∃ F, FiniteSet M F ∧ ∀ p, M.mem p D.I → ¬M.mem p F →
       M.ev x p=unit M p ∧ M.ev y p=unit M p := by
  obtain ⟨U,u,s⟩ := a.2.2
  obtain ⟨V,v,t⟩ := b.2.2
  have w := both_in M U V
  exact ⟨_,finite_union u v,fun p h n =>
    ⟨s p h (fun m => n (w.1 p m)),t p h (fun m => n (w.2 p m))⟩⟩

structure Space where
  C : M.obj
  spec : ∀ x, M.mem x C ↔ D.Good x

theorem space_exists : Nonempty D.Space := by
  obtain ⟨T,t⟩ := M.map_space D.I D.A
  obtain ⟨C,c⟩ := M.defineSet T D.Good (by unfold Good; stage16410)
  exact ⟨⟨C,fun x => (c _).trans ⟨And.right,fun h => ⟨(t _).mpr h.1,h⟩⟩⟩⟩

variable {D} (S : D.Space)

theorem Space.small (hk : M.InfiniteCard k) (si : M.AtMost D.I k) (sa : M.AtMost D.A k) :
    M.AtMost S.C k := by
  obtain ⟨T,t⟩ := M.cartesian D.I D.A
  obtain ⟨L,l,e⟩ := finite_subsets hk (product_low t hk si sa)
  obtain ⟨r,g⟩ := M.defineRel S.C L (fun x F => ∀ p, M.mem p D.I →
    ∀ y, M.atPair F p y ↔ M.ev x p=y ∧ ¬y=unit M p) (by stage16410)
  refine ZFCModel.trans (disjoint_codes g ?_ ?_) l
  · intro x hx
    obtain ⟨a,_,B,b,h⟩ := (S.spec x).mp hx
    obtain ⟨F,q⟩ := M.defineSet x (fun z =>
      ∃ p y, z=M.ordered p y ∧ ¬y=unit M p) (by stage16410)
    have cap : M.sub F T := by
      intro z u
      obtain ⟨m,p,y,rfl,_⟩ := (q z).mp u
      exact (t _).mpr ⟨_,_,(pair_domain a m).1,(pair_domain a m).2,rfl⟩
    have small : FiniteSet M F := by
      obtain ⟨n,hn,en⟩ := b
      refine finite_of_le (ZFCModel.trans ?_ (small_of_equinum en)) hn
      obtain ⟨v,w⟩ := M.defineRel F B (fun z p => z=M.ordered p (M.ev x p)) (by stage16410)
      apply disjoint_codes w
      · intro z u
        obtain ⟨m,p,y,rfl,ne⟩ := (q z).mp u
        have hp := (pair_domain a m).1
        have ey := (ev_map a hp).trans (map_at a m)
        exact ⟨p,Classical.byContradiction fun bad => ne (ey.symm.trans (h p hp bad)),
          by rw [ey]⟩
      exact fun _ _ _ _ _ _ u v => u.trans v.symm
    refine ⟨F,(e _).mpr ⟨cap,small⟩,?_⟩
    intro p hp y
    constructor
    · intro u
      obtain ⟨z,i,j,w,n⟩ := (q _).mp u
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) w
      exact ⟨(ev_map a hp).trans (map_at a z),n⟩
    · rintro ⟨rfl,ne⟩
      exact (q _).mpr ⟨by rw [ev_map a hp];exact (a.2 _ hp).2,_,_,rfl,ne⟩
  · intro x y F a b _ u v
    apply D.unique ((S.spec _).mp a) ((S.spec _).mp b)
    intro p m
    by_cases n : M.ev x p=unit M p
    · by_cases e : M.ev y p=unit M p
      · exact n.trans e.symm
      exact ((u p m _).mp ((v p m _).mpr ⟨rfl,e⟩)).1
    exact ((v p m _).mp ((u p m _).mpr ⟨rfl,n⟩)).1.symm

end Family
end IU16410.Stage
