import IU322Infinite
import IU311Printed

/-! Comparison with the published internal list and copy carriers. -/
open IU16410 IU823FO Function Set
open scoped Classical
noncomputable section
namespace IU322.Internal
universe u
variable (M : Model.{u})
set_option maxHeartbeats 1600000

def inverseAt (d f fallback y : M.obj) :=
  pick fallback fun x => M.mem x d ∧ read M f x = y

theorem inverseV (d f fallback : M.obj) : V (base M) (inverseAt M d f fallback) := by
  apply V.pick (r:=fun y x => M.mem x d ∧ read M f x = y) (V.const _)
  fo

theorem inverse_eq {d f : M.obj} (inj : IU311Internal.Injects M d f)
    (fallback : M.obj) {x : M.obj} (hx : M.mem x d) :
    inverseAt M d f fallback (read M f x) = x :=
  pick_spec ⟨hx,rfl⟩ fun _ h => inj _ _ h.1 hx h.2

theorem roster_small (a : M.obj) : IU311Internal.Xh M a ↔ Small M a := by
  constructor
  · intro ha
    have sub := ha.sub
    obtain ⟨p,_,hp⟩ := ha
    let R (x i : M.obj) := M.mem i M.omega ∧ read M p i = x ∧
      ∀ j, M.mem j M.omega → M.mem j i → read M p j ≠ x
    let f := fun x => pick M.empty (R x)
    have v : V (base M) f := by
      apply V.pick (r:=R) (V.const _)
      unfold R
      fo
    have k (x) (hx : M.mem x a) : R x (f x) := by
      let P (i : N M) := read M p i.v = x
      obtain ⟨i,u⟩ := Machine.least (P:=P) (by unfold P; fo) ((hp x).mp hx).2
      have e : R x i.v := ⟨i.ok,u.1,fun j hj => u.2 ⟨j,hj⟩⟩
      have eq : f x = i.v := pick_spec e fun j hj =>
        congrArg N.v (Machine.Smallest.eq (P:=P) (i:=⟨j,hj.1⟩)
          ⟨hj.2.1,fun n => hj.2.2 n.v n.ok⟩ u)
      rwa [eq]
    obtain ⟨g,hg,h⟩ := IU311Internal.map_exists a v
    refine ⟨sub,g,hg,fun x hx => ?_,fun x y hx hy eq => ?_⟩
    · rw [h _ hx]
      exact (k x hx).1
    · rw [h _ hx,h _ hy] at eq
      exact (k x hx).2.1.symm.trans ((congrArg (read M p) eq).trans (k y hy).2.1)
  · rintro ⟨sub,f,_,rng,inj⟩
    obtain ⟨p,hp,h⟩ := IU311Internal.map_exists M.omega (inverseV M a f (IU311Internal.blank M))
    have ev (x) (hx : M.mem x a) : read M p (read M f x) = x :=
      (h _ (rng _ hx)).trans (inverse_eq M inj _ hx)
    have either (i) (hi : M.mem i M.omega) :
        M.mem (read M p i) a ∨ read M p i = IU311Internal.blank M := by
      rw [h _ hi]
      rcases (pick_iff _ (fun x => M.mem x a ∧ read M f x = i)
        (inverseAt M a f (IU311Internal.blank M) i)).mp rfl with k|k
      · exact .inl k.1.1
      · exact .inr k.1
    refine ⟨p,⟨hp,fun i hi => (IU311Internal.letter_iff M _).mpr
      ((either i hi).imp (sub _) id)⟩,fun x => ⟨fun hx =>
        ⟨sub _ hx,⟨_,rng _ hx⟩,ev _ hx⟩,?_⟩⟩
    rintro ⟨hx,i,rfl⟩
    exact (either _ i.ok).resolve_right fun eq => IU311Internal.blank_invalid M (eq ▸ hx)

theorem roster_hat : IU311Internal.SetsH M = hat M :=
  M.ext _ _ fun x => (IU311Internal.mem_setsH M x).trans
    ((roster_small M x).trans (mem_hat M x).symm)

/-- A definable bijection from the two injections. The least closed
subset S of a sends points forward by f and uses the inverse of g
on the complement. All sets and graphs are in M. -/
theorem large_from_injections {a f g : M.obj} (sub : M.sub a (M.power M.omega))
    (hf : ∀ x, M.mem x a → M.mem (read M f x) M.omega)
    (fi : IU311Internal.Injects M a f)
    (hg : ∀ n, M.mem n M.omega → M.mem (read M g n) a)
    (gi : IU311Internal.Injects M M.omega g) : Large M a := by
  let closedUnder (b : M.obj) :=
    (∀ x, M.mem x a → (¬ ∃ n, M.mem n M.omega ∧ read M g n = x) → M.mem x b) ∧
    ∀ x, M.mem x b → M.mem (read M g (read M f x)) b
  have d : IU823FO.D (base M) (fun x => ∀ b, closedUnder b → M.mem x b) := by
    unfold closedUnder
    fo
  obtain ⟨S,hS⟩ := sep a d
  have cl : closedUnder S := by
    constructor
    · exact fun x hx h => (hS _).mpr ⟨hx,fun _ k => k.1 _ hx h⟩
    · intro x hx
      obtain ⟨ha,h⟩ := (hS _).mp hx
      exact (hS _).mpr ⟨hg _ (hf _ ha),fun b k => k.2 _ (h b k)⟩
  let inv := inverseAt M M.omega g M.empty
  have right (x) (hx : M.mem x a) (nx : ¬ M.mem x S) :
      M.mem (inv x) M.omega ∧ read M g (inv x) = x := by
    obtain ⟨n,hn,rfl⟩ := Classical.byContradiction
      (show ¬ (¬ ∃ n, M.mem n M.omega ∧ read M g n = x) from fun h => nx (cl.1 _ hx h))
    unfold inv
    rw [inverse_eq M gi _ hn]
    exact ⟨hn,rfl⟩
  let F (x) := if M.mem x S then read M f x else inv x
  have v : V (base M) F := V.ite ((V.root M).mem (V.const _))
    ((V.const f).rd (V.root M)) (inverseV M _ _ _)
  have cross (x y) (sx : M.mem x S) (hy : M.mem y a) (ny : ¬ M.mem y S) :
      read M f x ≠ inv y := by
    intro eq
    have k := cl.2 x sx
    rw [eq,(right _ hy ny).2] at k
    exact ny k
  refine large_of M sub v (fun x hx => ?_) (fun x y hx hy eq => ?_) (fun n hn => ?_)
  · unfold F
    split
    · exact hf _ hx
    next h => exact (right _ hx h).1
  · unfold F at eq
    split_ifs at eq with i j j
    · exact fi _ _ hx hy eq
    · exact (cross x y i hy j eq).elim
    · exact (cross y x j hx i eq.symm).elim
    · exact (right _ hx i).2.symm.trans
        ((congrArg (read M g) eq).trans (right _ hy j).2)
  · by_cases h : ∃ x, M.mem x S ∧ read M f x = n
    · obtain ⟨x,hx,eq⟩ := h
      exact ⟨x,((hS _).mp hx).1,by simp [F,hx,eq]⟩
    · obtain ⟨B,hB⟩ := sep S ((V.root M).eq (V.const (read M g n))).neg
      have q : closedUnder B := by
        constructor
        · exact fun x hx e => (hB _).mpr ⟨cl.1 _ hx e,fun he => e ⟨n,hn,he.symm⟩⟩
        · intro x hx
          have sx := ((hB _).mp hx).1
          exact (hB _).mpr ⟨cl.2 x sx,fun eq => h
            ⟨x,sx,gi _ _ (hf x ((hS _).mp sx).1) hn eq⟩⟩
      have no : ¬ M.mem (read M g n) S :=
        fun hn' => ((hB _).mp (((hS _).mp hn').2 _ q)).2 rfl
      exact ⟨_,hg n hn,(ite_eq_right no).trans (inverse_eq M gi _ hn)⟩

theorem roster_large (a : M.obj) : IU311Internal.X M a ↔ Large M a := by
  constructor
  · rintro ⟨h,g,_,gi,hg⟩
    obtain ⟨sub,f,_,hf,fi⟩ := (roster_small M _).mp h
    exact large_from_injections M sub hf fi hg gi
  · rintro ⟨sub,f,hf,h,fi,onto⟩
    obtain ⟨g,hg,k⟩ := IU311Internal.map_exists M.omega (inverseV M a f M.empty)
    have e (n) (hn : M.mem n M.omega) : M.mem (read M g n) a ∧ read M f (read M g n) = n := by
      obtain ⟨x,hx,rfl⟩ := onto n hn
      rw [k _ hn,inverse_eq M fi _ hx]
      exact ⟨hx,rfl⟩
    exact ⟨(roster_small M _).mpr ⟨sub,f,hf,h,fi⟩,g,hg,
      fun x y hx hy eq => (e x hx).2.symm.trans ((congrArg (read M f) eq).trans (e y hy).2),
      fun n hn => (e n hn).1⟩

theorem copy_injection {e l : M.obj} (h : IU311Internal.Copy M e l) :
    injection M e (hat M) (space M) := by
  rw [← roster_hat]
  exact ⟨h.1,fun x hx => (mem_space M _).mpr ((roster_large M _).mp
    (h.2.2.1 x ((IU311Internal.mem_setsH M _).mp hx))),h.2.1⟩

end IU322.Internal
