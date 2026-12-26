import Payoff224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

variable [Logic M] {T U k : M.obj}

def fiber (M : Model.{u}) (T k n : M.obj) := onSet M T fun t => read M k t = n

theorem fiber_mem (T k n t : M.obj) :
    M.mem t (fiber M T k n) ↔ M.mem t T ∧ read M k t = n :=
  on_iff _ (Logic.eq (Logic.get (Logic.fixed k) Logic.root) (Logic.fixed n)) _

theorem inv_mem (T k n t : M.obj) :
    M.mem t (inverse M T k n) ↔ M.mem t T ∧ M.mem (read M k t) n :=
  on_iff _ (Logic.mem (Logic.get (Logic.fixed k) Logic.root) (Logic.fixed n)) _

theorem combine (u : UF M T U) {A B C : M.obj} (a : M.mem A U) (b : M.mem B U)
    (c : M.sub C T) (h : ∀ x, M.mem x A → M.mem x B → M.mem x C) : M.mem C U :=
  u.up _ _ (u.meet _ _ a b) (fun x hx =>
    let e := (on_iff A (Logic.mem Logic.root (Logic.fixed B)) x).mp hx
    h x e.1 e.2) c

theorem minus (T B t : M.obj) :
    M.mem t (onSet M T fun x => ¬ M.mem x B) ↔ M.mem t T ∧ ¬ M.mem t B :=
  on_iff _ (Logic.neg (Logic.mem Logic.root (Logic.fixed B))) _

variable [Moves M]

theorem bounded (u : UF M T U) (n : N M) (h : M.mem (inverse M T k n.v) U) :
    ∃ i : N M, M.mem (fiber M T k i.v) U := by
  let Z := onSet M M.omega fun z => M.mem (inverse M T k z) U
  have z (x) : M.mem x Z ↔ M.mem x M.omega ∧ M.mem (inverse M T k x) U := by
    apply on_iff; apply Logic.mem; unfold inverse; apply setV; code224
    exact Logic.fixed _
  have ne : Z ≠ M.empty := fun e => M.empty_spec _ (e ▸ (z n.v).mpr ⟨n.ok,h⟩)
  have m := first_min (Z:=Z) (fun x a => ((z x).mp a).1) ne
  obtain ⟨o,p⟩ := (z _).mp m.1
  have nq : first M Z ≠ M.empty := by
    intro e; rw [e] at p
    exact u.proper (u.up _ _ p (fun t ht => (M.empty_spec _ ((inv_mem _ _ _ _).mp ht).2).elim)
      (fun t ht => (M.empty_spec _ ht).elim))
  obtain ⟨i,r⟩ := Moves.cases (M:=M) ⟨first M Z,o⟩ |>.resolve_left (fun e => nq (congrArg N.v e))
  have e : first M Z = M.succ i.v := congrArg N.v r
  have s (x) : M.mem x (first M Z) ↔ M.mem x i.v ∨ x = i.v := by
    rw [e,Sets.succ,M.union_spec]
    simp only [Sets.singleton,M.pair_spec]
    constructor
    · rintro ⟨_,rfl|rfl,a⟩
      · exact .inl a
      · exact .inr (by simpa only [M.pair_spec,or_self] using a)
    · rintro (a|a)
      · exact ⟨_,.inl rfl,a⟩
      · exact ⟨_,.inr rfl,(M.pair_spec _ _ _).mpr (.inl a)⟩
  have no : ¬ M.mem (inverse M T k i.v) U := fun a =>
    m.2 _ ((s _).mpr (.inr rfl)) ((z _).mpr ⟨i.ok,a⟩)
  have v := (u.dec _ (show M.sub (inverse M T k i.v) T from
    fun t ht => ((inv_mem _ _ _ _).mp ht).1)).mpr no
  refine ⟨i,combine u p v (fun t ht => ((fiber_mem _ _ _ _).mp ht).1) ?_⟩
  intro t a b
  obtain ⟨ht,r⟩ := (inv_mem _ _ _ _).mp a
  exact (fiber_mem _ _ _ _).mpr ⟨ht, ((s _).mp r).resolve_left fun l =>
    ((minus _ _ _).mp b).2 ((inv_mem _ _ _ _).mpr ⟨ht,l⟩)⟩

theorem firstBound {p q : F M} {n : N M} (h : Lead p q n)
    (g : Lead q (fun i => p (S i)) n) : n < p 0 := by
  obtain ⟨i,a,b⟩ := h
  obtain ⟨j,c,d⟩ := g
  rcases Moves.cases i with rfl|⟨k,rfl⟩
  · exact a
  rcases Logic.split (S k) j with l|l
  · exact (d k (Moves.succLt.mp l) a).elim
  · exact (b j l c).elim

theorem secondFalse {p q r : F M} (hp : Inside p) (e : ∀ i, p (S i) = cp (S i) (r i))
    (n : N M) (a : ¬ Lead p q n) (b : ¬ Lead q r n) : False := by
  obtain ⟨P,g⟩ := hp
  let Z := onSet M M.omega fun x => M.mem n.v (read M P x)
  have z (x) : M.mem x Z ↔ M.mem x M.omega ∧ M.mem n.v (read M P x) :=
    on_iff _ (Logic.mem (Logic.fixed n.v) (Logic.get (Logic.fixed P) Logic.root)) _
  have t (i : N M) : M.mem i.v Z ↔ n < p i := by
    rw [z,graph_read g,and_iff_right i.ok]; rfl
  have v : M.mem (S n).v Z := (t _).mpr (Moves.succLt.mp (by rw [e]; exact Moves.ll _ _))
  have m := first_min (Z:=Z) (fun x h => ((z x).mp h).1)
    (fun h => M.empty_spec _ (h ▸ v))
  let i : N M := ⟨first M Z,((z _).mp m.1).1⟩
  refine a ⟨i,(t _).mp m.1,fun j hj s => b ⟨j,s,fun k hk d => ?_⟩⟩
  have l : S k < i := by
    rcases (Moves.succLt.mpr hk : S k ≤ j) with rfl|u
    · exact hj
    exact Moves.trans u (.inr hj)
  exact m.2 _ l ((t _).mpr (by rw [e]; exact Moves.trans d (Moves.rr _ _)))

theorem atom (ad : AD M) (u : UF M T U) (hk : Maps M T M.omega k) :
    ∃ i : N M, M.mem (fiber M T k i.v) U := by
  obtain ⟨turn,s,hs,w⟩ := game T U k ad
  by_cases ht : turn
  · rw [propext (iff_true_intro ht)] at w
    obtain ⟨p,q,⟨P,g⟩,⟨Q,h⟩,⟨R,l⟩,a,b⟩ := twoFirst hs
    apply bounded (k:=k) u (p 0)
    refine combine u ((w p q P Q g h a).mpr trivial) ((w _ _ Q R h l b).mpr trivial)
      (fun t ht => ((inv_mem _ _ _ _).mp ht).1) ?_
    intro t x y
    have v := u.sub _ ((w p q P Q g h a).mpr trivial) t x
    let n : N M := ⟨_,hk.1 _ v⟩
    exact (inv_mem _ _ _ _).mpr ⟨v,firstBound ((race_read T k g h n rfl).mp x).2
      ((race_read T k h l n rfl).mp y).2⟩
  rw [propext (iff_false_intro ht)] at w
  obtain ⟨p,q,r,⟨P,g⟩,⟨Q,h⟩,⟨R,l⟩,a,b,e⟩ := twoSecond hs
  have sub (P Q) : M.sub (race M T k P Q) T := by
    intro t x
    exact ((on_iff T (p:=fun t => ahead M P Q (read M k t)) (by unfold ahead; code224) _).mp x).1
  have v := (u.dec _ (sub P Q)).mpr (w p q P Q g h a).mp
  have v' := (u.dec _ (sub Q R)).mpr (w q r Q R h l b).mp
  exfalso
  apply u.proper
  refine combine u v v' (fun t h => (M.empty_spec _ h).elim) ?_
  intro t x y
  obtain ⟨z,x⟩ := (minus _ _ _).mp x
  let n : N M := ⟨_,hk.1 _ z⟩
  exact (secondFalse ⟨_,g⟩ e n (fun h' => x ((race_read T k g h n rfl).mpr ⟨z,h'⟩))
    (fun h' => ((minus _ _ _).mp y).2 ((race_read T k h l n rfl).mpr ⟨z,h'⟩))).elim

end IU224
