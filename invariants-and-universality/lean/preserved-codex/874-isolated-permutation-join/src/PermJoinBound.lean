import PermJoinReadback
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

open IU823FO
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ} {u v l m : Γ → B.obj}
variable {j i x' : M.obj}

/-- The exact register reducibility graph on the real carrier. This is a
specification of a code, not an existence axiom. -/
def CodesRed (M : Sets.{u}) (C R : M.obj) :=
  ∀ v, M.mem v C → ∀ w, M.mem w C → (M.atPair R v w ↔ red M v w)

def Upper (M : Sets.{u}) (C b U δ x j w : M.obj) :=
  M.mem w C ∧ red M (M.app b j) w ∧
    ∀ i, M.mem i U → M.app δ i = j → ∀ v, M.mem v (M.app x i) → red M v w

def Least (M : Sets.{u}) (C b U δ x j w : M.obj) :=
  Upper M C b U δ x j w ∧ ∀ v, Upper M C b U δ x j v → red M w v

def Block (M : Sets.{u}) (C b U δ x j d : M.obj) :=
  ∀ w, M.mem w d ↔ Least M C b U δ x j w

def Test (M : Sets.{u}) (C R b U δ x j w : M.obj) :=
  M.mem w C ∧ (∃ p, M.atPair b j p ∧ M.atPair R p w) ∧
    ∀ i, M.mem i U → M.atPair δ i j → ∀ s, M.atPair x i s →
      ∀ v, M.mem v s → M.atPair R v w

def MinTest (M : Sets.{u}) (C R b U δ x j w : M.obj) :=
  Test M C R b U δ x j w ∧ ∀ v, Test M C R b U δ x j v → M.atPair R w v

def Cell (M : Sets.{u}) (C R b U δ x j d : M.obj) :=
  ∀ w, M.mem w d ↔ MinTest M C R b U δ x j w

theorem dTest (C R b δ : B.obj) (dU : V A u) (dx : V A v) (dj : V A l) (dw : V A m) :
    D A (fun a => Test B.toSets C R b (u a) δ (v a) (l a) (m a)) := by
  unfold Test
  refine (dw.mem (V.const _)).and (D.and ?_ ?_)
  · apply D.ex
    exact (atD (V.const b) dj.up (V.last _)).and (atD (V.const R) (V.last _) dw.up)
  · apply D.all
    refine ((V.last _).mem dU.up).imp ((atD (V.const δ) (V.last _) dj.up).imp ?_)
    apply D.all
    refine (atD dx.up.up (V.last _).up (V.last _)).imp ?_
    apply D.all
    exact ((V.last _).mem (V.last _).up).imp (atD (V.const R) (V.last _) dw.up.up.up)

theorem dMin (C R b δ : B.obj) (dU : V A u) (dx : V A v) (dj : V A l) (dw : V A m) :
    D A (fun a => MinTest B.toSets C R b (u a) δ (v a) (l a) (m a)) :=
  (dTest C R b δ dU dx dj dw).and (D.all
    ((dTest C R b δ dU.up dx.up dj.up (V.last _)).imp
      (atD (V.const R) dw.up (V.last _))))

theorem dCell (C R b U δ : B.obj) (dx : V A v) (dj : V A l) (dd : V A m) :
    D A (fun a => Cell B.toSets C R b U δ (v a) (l a) (m a)) :=
  D.all (((V.last _).mem dd.up).iff (dMin C R b δ (V.const U) dx.up dj.up (V.last _)))

include z
theorem test_iff (cr : CodesRed M C R) (hb : M.Map b J C) (hu : M.sub U I)
    (hd : M.Map δ U K) (hx : tuple M C I x) (hj : M.mem j J) (w : M.obj) :
    Test M C R b U δ x j w ↔ Upper M C b U δ x j w := by
  apply and_congr_right
  intro wc
  apply and_congr
  · rw [← cr _ (hb.2 _ hj).1 _ wc]
    exact ⟨fun ⟨_,e,h⟩ => (z.app_eq hb e).symm ▸ h,fun h => ⟨_,(hb.2 _ hj).2,h⟩⟩
  · constructor
    · intro h i m e v mv
      have xi := hx.1.2 _ (hu _ m)
      exact (cr _ ((z.power_spec _ _).mp xi.1 _ mv) _ wc).mp
        (h _ m ((z.graph_iff hd m).mpr e) _ xi.2 _ mv)
    · intro h i m e s hs v mv
      have t := z.app_eq hx.1 hs
      subst s
      exact (cr _ ((z.power_spec _ _).mp (hx.1.2 _ (hu _ m)).1 _ mv) _ wc).mpr
        (h _ m (z.app_eq hd e) _ mv)

theorem min_iff (cr : CodesRed M C R) (hb : M.Map b J C) (hu : M.sub U I)
    (hd : M.Map δ U K) (hx : tuple M C I x) (hj : M.mem j J) (w : M.obj) :
    MinTest M C R b U δ x j w ↔ Least M C b U δ x j w := by
  have e := test_iff z cr hb hu hd hx hj
  unfold MinTest Least
  simp only [e]
  exact and_congr_right fun h => forall_congr' fun _ => forall_congr' fun t => cr _ h.1 _ t.1

theorem cell_iff (cr : CodesRed M C R) (hb : M.Map b J C) (hu : M.sub U I)
    (hd : M.Map δ U K) (hx : tuple M C I x) (hj : M.mem j J) (d : M.obj) :
    Cell M C R b U δ x j d ↔ Block M C b U δ x j d :=
  forall_congr' fun _ => iff_congr Iff.rfl (min_iff z cr hb hu hd hx hj _)

theorem block_set (cr : CodesRed M C R) (hb : M.Map b J C) (hu : M.sub U I)
    (hd : M.Map δ U K) (hx : tuple M C I x) (hj : M.mem j J) :
    ∃ d, M.mem d (M.power C) ∧ Block M C b U δ x j d := by
  obtain ⟨d,e⟩ := IU823FO.sep C (dMin C R b δ (V.const U) (V.const x) (V.const j)
    (V.root (Link.carrier z)))
  refine ⟨d,(z.power_spec _ _).mpr (fun _ t => ((e _).mp t).1),?_⟩
  intro w
  rw [e,min_iff z cr hb hu hd hx hj]
  exact ⟨And.right,fun t => ⟨t.1.1,t⟩⟩
end IU874.PermJoin
