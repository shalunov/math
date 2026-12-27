import S8111Result

/-! Finite traces of an actual internal path. Internal Replacement and Foundation rule out a final pending tail. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Zero
universe u
variable {M : Model.{u}}
open Classical Phase
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


structure Through (T : Tree M) (k : N M) (f J p : M.obj) : Prop where
  path : Path T p
  stem : cut p (reply k) = f
  follows : Follows M True J p

theorem trace_cut (d : FiniteSwitch c k s A z a Q w f B F X G t L J H) (v : Through T k f J p) (l : reply k ≤ n) :
    M.mem (cut p n) H := by
  have a := path_order v.path l
  rw [v.stem] at a
  apply (d.domain _).mpr
  refine ⟨v.path.2 n,a,?_⟩
  rw [v.path.depth_eq]
  intro i r turn
  have b : i < n := r
  rw [cut_get _ b,v.path.1.cut_cut (down _) (le_of_lt b)]
  exact v.follows _ i.ok turn

theorem at_level (d : FiniteSwitch c k s A z a Q w f B F X G t L J H) (v : Through T k f J p) (l : finish k ≤ n) :
    Invariant c k s z a Q w f X (cut p n) :=
  d.policy.invariant ((d.domain _).mp (trace_cut d v (ll (le_of_lt (later _)) l)))
    (by rwa [v.path.depth_eq])

def NoLock (T : Tree M) (P : M.obj) (k : N M) (Q p : M.obj) :=
  ∀ i : N M, finish k ≤ i → ¬Locked T P k Q (cut p i)

theorem pending_tail (d : FiniteSwitch c k s A z a Q w f B F X G t L J H) (v : Through T k f J p) (h : NoLock T P k Q p)
    (l : finish k ≤ n) (b : Pending T P k Q X (cut p n)) (r : n ≤ m) :
    Pending T P k Q X (cut p m) := by
  have a := at_level d v (ll l r)
  apply a.pending_iff.mpr
  refine ⟨mt (a.good.exact d.policy.setup.region).2.2.mpr (h m (ll l r)),fun e => ?_⟩
  have u := e.initial (v.path.2 m) (n:=n) (by rwa [v.path.depth_eq])
  rw [v.path.1.cut_cut (down m) r] at u
  exact ((at_level d v l).pending_iff.mp b).2 u

def ranks (M : Model.{u}) (G p : M.obj) (n : N M) :=
  draw M M.omega (fun x => read M G (cut p (plus n (asN M x))))

theorem ranks_exact (M : Model.{u}) (G p : M.obj) (n : N M) :
    Exact M M.omega (fun x => read M G (cut p (plus n (asN M x)))) (ranks M G p n) :=
  draw_spec _ ((V.const G).rd (cutD (V.const p) ((Num.const n).add (Num.norm (V.root M)))))

theorem ranks_get (G p : M.obj) (n i : N M) :
    read M (ranks M G p n) i.v = read M G (cut p (plus n i)) := by
  rw [(ranks_exact _ _ _ _).get i.ok,asN_v]

theorem safe_tail (d : FiniteSwitch c k s A z a Q w f B F X G t L J H) (v : Through T k f J p) (h : NoLock T P k Q p)
    (l : finish k ≤ n) : Safe T k Q X (cut p n) := by
  refine (at_level d v l).good.2.2.2.resolve_right ?_
  intro e
  have b := e.resolve_right (h n l)
  apply Reach.no_descent (f:=fun i => read M (ranks M G p n) i.v)
    ((V.const _).rd (Num.norm (V.root M)).v)
  intro i
  have u := leP n i
  have a := trace_cut d v (ll (le_of_lt (later k)) (ll (ll l u) (le_of_lt (next _))))
  have t := d.descent _ a _ (ll l u) (by rw [v.path.depth_eq]; exact next _) (by
    rw [v.path.1.cut_cut (down _) (le_of_lt (next _))]
    exact pending_tail d v h l b u)
  rw [v.path.1.cut_cut (down _) (le_of_lt (next _)),v.path.1.cut_cut (down _) (refl _)] at t
  rw [ranks_get,ranks_get,ps]
  exact t.2

end IU8111DC.TreeGame.Challenge.Zero
