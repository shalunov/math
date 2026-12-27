import DyaFiniteBounds
/-! A finite list of distinct points admits pairwise disjoint cylinders.
For a given output length we then take the least adequate common width. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {H x y i k f : V.obj}

def Split (V : ZFCModel.{0}) (x y i : V.obj) :=
  ¬(V.mem i x ↔ V.mem i y) ∧ MatchesWord V x y i

theorem split_first (hx : V.mem x (C V)) (hy : V.mem y (C V)) (e : x ≠ y) :
    ∃ i, V.mem i V.omega ∧ Split V x y i := by
  obtain ⟨D,h⟩ := V.cut V.omega (push x (V.env y))
    (fun s => ¬(V.mem (s 0) (s 1) ↔ V.mem (s 0) (s 2))) (by int16410)
  have ne : D ≠ V.empty := by
    intro u
    apply e
    apply V.laws.ext
    intro j
    by_cases w : V.mem j V.omega
    · exact Classical.byContradiction fun n => nonempty_set ((h j).mpr ⟨w,n⟩) u
    · exact ⟨fun t => (w ((V.laws.power_spec _ _).mp hx _ t)).elim,
        fun t => (w ((V.laws.power_spec _ _).mp hy _ t)).elim⟩
  obtain ⟨j,hj,m⟩ := V.laws.foundation D ne
  obtain ⟨w,n⟩ := (h j).mp hj
  exact ⟨j,w,n,fun l t => Classical.byContradiction fun b =>
    m l t ((h l).mpr ⟨V.omega_ord.1 _ w _ t,b⟩)⟩

theorem separate (sm : FiniteSet V H) (sub : V.sub H (C V)) :
    ∃ k, V.mem k V.omega ∧ ∀ x y, V.mem x H → V.mem y H → MatchesWord V x y k → x = y := by
  obtain ⟨D,hD⟩ := V.cut V.omega (V.env H)
    (fun s => ∃ x y, V.mem x (s 1) ∧ V.mem y (s 1) ∧ Split V x y (s 0))
    (by unfold Split MatchesWord; int16410)
  change ∀ j, V.mem j D ↔ V.mem j V.omega ∧ ∃ x y, V.mem x H ∧ V.mem y H ∧ Split V x y j at hD
  obtain ⟨r,hr⟩ := V.relate H D (V.env H)
    (fun s => ∃ y, V.mem y (s 2) ∧ Split V (s 0) y (s 1)) (by unfold Split MatchesWord; int16410)
  change V.Rel H D r (fun x j => ∃ y, V.mem y H ∧ Split V x y j) at hr
  have small : FiniteSet V D := by
    apply finite_cover (R := r) sm
    · intro j hj
      obtain ⟨_,x,y,hx,hy,e⟩ := (hD _).mp hj
      exact ⟨x,hx,(hr.2 _ _ hx hj).mpr ⟨y,hy,e⟩⟩
    intro x hx B hB
    obtain ⟨s,hs⟩ := V.relate H B (V.env x)
      (fun v => Split V (v 2) (v 0) (v 1)) (by unfold Split MatchesWord; int16410)
    change V.Rel H B s (Split V x) at hs
    apply finite_cover (R := s) sm
    · intro j hj
      obtain ⟨u,t⟩ := (hB _).mp hj
      obtain ⟨y,hy,e⟩ := (hr.2 _ _ hx u).mp t
      exact ⟨y,hy,(hs.2 _ _ hy hj).mpr e⟩
    intro y hy A hA
    have prop (j) (hj : V.mem j A) : V.mem j V.omega ∧ Split V x y j := by
      obtain ⟨u,t⟩ := (hA j).mp hj
      exact ⟨((hD _).mp ((hB _).mp u).1).1,(hs.2 _ _ hy u).mp t⟩
    apply one_fiber
    intro j l hj hl
    obtain ⟨o,d,m⟩ := prop _ hj
    obtain ⟨p,b,n⟩ := prop _ hl
    rcases V.omega_ord.2.2 _ _ o p with t|t|t
    · exact t
    · exact (d (n _ t)).elim
    · exact (b (m _ t)).elim
  obtain ⟨k,hk,b⟩ := finite_max small (fun _ t => ((hD _).mp t).1)
  refine ⟨k,hk,?_⟩
  intro x y hx hy m
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,hj,d⟩ := split_first (sub _ hx) (sub _ hy) ne
  exact d.1 (m _ (b _ ((hD _).mpr ⟨hj,x,y,hx,hy,d⟩)))

def Fits (V : ZFCModel.{0}) (H f i k : V.obj) :=
  ∀ x y a b, V.mem x H → V.mem y H → V.atPair f x a → V.atPair f y b →
    MatchesWord V x y k → MatchesWord V a b i

theorem least_width (sm : FiniteSet V H) (sub : V.sub H (C V))
    (m : V.Map f (C V) (C V)) (i : V.obj) :
    ∃ k, V.mem k V.omega ∧ Fits V H f i k ∧ ∀ j, V.mem j k → ¬ Fits V H f i j := by
  obtain ⟨D,h⟩ := V.cut V.omega (push H (push f (V.env i)))
    (fun s => Fits V (s 1) (s 2) (s 3) (s 0)) (by unfold Fits MatchesWord; int16410)
  change ∀ k, V.mem k D ↔ V.mem k V.omega ∧ Fits V H f i k at h
  obtain ⟨l,hl,b⟩ := separate sm sub
  have g : Fits V H f i l := by
    intro x y a z hx hy p q t
    have e := b _ _ hx hy t
    subst y
    rw [← map_at m p,← map_at m q]
    exact fun _ _ => Iff.rfl
  obtain ⟨k,hk,r⟩ := V.laws.foundation D (nonempty_set ((h _).mpr ⟨hl,g⟩))
  obtain ⟨t,w⟩ := (h _).mp hk
  exact ⟨k,t,w,fun j e d => r _ e ((h _).mpr ⟨V.omega_ord.1 _ t _ e,d⟩)⟩

def Gives (V : ZFCModel.{0}) (H f i k a b : V.obj) :=
  ∀ x y, V.mem x H → V.atPair f x y → MatchesWord V x a k → MatchesWord V y b i

theorem word_table (d : Fits V H f i k) :
    ∃ t, V.Map t (V.power k) (V.power i) ∧
      ∀ a, V.sub a k → Gives V H f i k a (V.app t a) := by
  obtain ⟨r,hr⟩ := V.relate (V.power k) (V.power i) (push H (push f (push i (V.env k))))
    (fun s => Gives V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold Gives MatchesWord; int16410)
  change V.Rel (V.power k) (V.power i) r (Gives V H f i k) at hr
  obtain ⟨t,m,h⟩ := select hr (fun a _ => by
    by_cases b : ∃ x y, V.mem x H ∧ V.atPair f x y ∧ MatchesWord V x a k
    · obtain ⟨x,y,hx,u,z⟩ := b
      obtain ⟨v,hv,e⟩ := trace V y i
      refine ⟨v,hv,?_⟩
      intro w l hw p q j hj
      exact (d w x l y hw hx p u (fun n hn => (q n hn).trans (z n hn).symm) j hj).trans
        ⟨fun g => (e _).mpr ⟨hj,g⟩,fun g => ((e _).mp g).2⟩
    · exact ⟨V.empty,(V.laws.power_spec _ _).mpr (fun j u => (V.laws.empty_spec j u).elim),
        fun x y hx u z => (b ⟨x,y,hx,u,z⟩).elim⟩)
  exact ⟨t,m,fun a u => h a ((V.laws.power_spec _ _).mpr u)⟩

end IU13B2.Dyadic
