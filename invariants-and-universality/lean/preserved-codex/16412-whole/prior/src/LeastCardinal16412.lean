import CoverFormula16412

/-! The least cardinal is found by internal foundation on a separated set of
ordinals. Every competitor may have an arbitrary internal index set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
namespace IU16410.Spectrum
open ZFCModel
universe u

variable {M : ZFCModel.{u}} {p l q b : M.obj}

def LeastTest (N : ZFCModel.{u}) (o ω t d p l k q : N.obj) :=
  N.Card q ∧ CoverTest N o ω t d p l k q ∧
    ∀ a, N.mem a q → N.Card a → ¬ CoverTest N o ω t d p l k a

theorem dLeastTest (N : ZFCModel.{u}) (o w t d p l k q : Nat) :
    N.D (fun s => LeastTest N (s o) (s w) (s t) (s d) (s p) (s l) (s k) (s q)) := by
  unfold LeastTest
  repeat' first | apply dCoverTest | apply D.card | apply D.atom | apply D.both | apply D.neg |
    apply D.imp | apply D.every

theorem least_test (hp : M.mem p M.omega) :
    LeastTest M M.empty M.omega M.two (M.succ (M.succ M.two)) p l M.K q ↔
      Minimum (mode M p) l M.K q := by
  constructor
  · rintro ⟨card,yes,least⟩
    have bottom (A : HostList M) (h : Covers (mode M p) l M.K A) : M.AtMost q A.index := by
      by_contra bad
      obtain ⟨a,ca,m,le⟩ := below_cardinal (M := M) card bad
      exact least _ m ca ((achievable (l := l) hp).mpr ⟨A,le,h⟩)
    obtain ⟨A,le,h⟩ := (achievable (l := l) (q := q) hp).mp yes
    exact ⟨card,⟨A,antisymm (M := M) le (bottom A h),h⟩,bottom⟩
  · rintro ⟨card,⟨A,e,h⟩,least⟩
    refine ⟨card,(achievable (l := l) (q := q) hp).mpr
      ⟨A,small_of_equinum (M := M) e,h⟩,?_⟩
    intro a ha _ ok
    obtain ⟨B,le,v⟩ := (achievable (l := l) (q := a) hp).mp ok
    exact smaller (M := M) card ha (trans (M := M) (least _ v) le)

theorem minimum_exists (hb : M.Card b) (hp : M.mem p M.omega)
    (upper : Achievable M p l b) :
    ∃ q, M.mem q (M.succ b) ∧ Minimum (mode M p) l M.K q := by
  obtain ⟨S,hS⟩ := M.cut (M.succ b) (push M.empty (push M.omega (push M.two
    (push (M.succ (M.succ M.two)) (push p (push l (M.env M.K)))))))
    (fun s => M.Card (s 0) ∧ CoverTest M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0))
    (by apply D.both; apply D.card; apply dCoverTest)
  change ∀ q, M.mem q S ↔ M.mem q (M.succ b) ∧ M.Card q ∧ Achievable M p l q at hS
  obtain ⟨q,m,no⟩ := M.laws.foundation S
    (nonempty_set (M := M) ((hS b).mpr ⟨(M.mem_succ b b).mpr (.inr rfl),hb,upper⟩))
  obtain ⟨le,card,c⟩ := (hS _).mp m
  refine ⟨q,le,(least_test hp).mp ⟨card,c,?_⟩⟩
  intro a ha ca can
  apply no _ ha
  refine (hS _).mpr ⟨(M.mem_succ _ _).mpr (.inl ?_),ca,can⟩
  rcases (M.mem_succ _ _).mp le with e|rfl
  · exact hb.1.1 _ e _ ha
  · exact ha

theorem large_list (E : CohenExtension.{u}) {b : E.extension.obj}
    (hb : E.extension.Next E.extension.K b) :
    ∃ A : HostList E.extension, A.index = b ∧
      Covers (unrestricted E.extension) E.extension.K E.extension.K A := by
  let N := E.extension
  obtain ⟨A,le,size,all⟩ := catalogue E hb
  obtain ⟨G,small⟩ := trivial_profile (M := N) (p := N.two) (.inl rfl)
  have one : N.AtMost N.one N.K := single_bound (M := N)
    (fun _ h => only_zero (M := N) h) (omega_sub N.laws.K_spec.1 _ N.laws.infinity.1.1)
  obtain ⟨i,hi,_⟩ := all G (trans (M := N) (small_of_equinum (M := N) small.size) one)
  exact reindex (C := unrestricted N) (l := N.K) (k := N.K) A le ⟨i,hi⟩
    ⟨size,fun H h _ => all H h⟩

theorem minimum_all (E : CohenExtension.{u}) {b : E.extension.obj}
    (hb : E.extension.Next E.extension.K b) :
    ∀ l p, E.extension.sub l E.extension.K → E.extension.mem p E.extension.omega →
      ∃ q, E.extension.mem q (E.extension.succ b) ∧
        Minimum (mode E.extension p) l E.extension.K q := by
  let N := E.extension
  obtain ⟨A,he,h⟩ := large_list E hb
  intro l p hl hp
  apply minimum_exists (M := N) hb.1 hp
  apply (achievable hp).mpr
  refine ⟨A,?_,h.1,?_⟩
  · rw [he]
    exact N.refl_bound _
  · intro G hg _
    exact h.2 G (trans (M := N) hg (sub_bound (M := N) hl)) trivial

end IU16410.Spectrum
