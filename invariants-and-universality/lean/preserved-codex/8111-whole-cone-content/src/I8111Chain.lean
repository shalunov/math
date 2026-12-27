import I8111Tail

/-! The eventual enlarged words form one coherent family on an actual internal graph. Earlier turns use the fixed ask history. -/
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


structure Chain (c : ClosedPayoff T P) (k : N M) (s z p U : M.obj) (l : N M) : Prop where
  path : Path T p
  long : finish k ≤ l
  runs : ∀ n : N M, l ≤ n → Run T P k n (read M U (cut p n))
  projects : ∀ n : N M, l ≤ n → read M (projectionGraph T P k) (read M U (cut p n)) = cut p n
  short : ∀ n : N M, l ≤ n → cut (read M U (cut p n)) (ask k) = z
  agrees : ∀ n : N M, l ≤ n → AgreesFromAsk M k s (read M U (cut p n)) n
  coherent : ∀ i j : N M, l ≤ i → i ≤ j → cut (read M U (cut p j)) i = read M U (cut p i)

theorem safe_chain (d : FiniteSwitch c k s A z a Q w f B F X G t L J H) (v : Through T k f J p) (h : NoLock T P k Q p) :
    let b := cut p (finish k)
    let R := Positive.defense T k Q b X
    let U := Positive.lifts T k w b R
    Success T P Q b R ∧ Chain c k s z p U (finish k) := by
  have u := (at_level d v (refl (finish k))).good
  have b := (d.policy.setup.yes u.2.1 u.2.2.1 (safe_tail d v h (refl _))).1
  rw [v.path.1.cut_cut (down _) (refl _)] at b
  have r := b.family
  have mem (i) (e : finish k ≤ i) := (r.allowed (cut p i)).mpr
    ⟨(safe_tail d v h e).1,path_order v.path e,(safe_tail d v h e).2⟩
  refine ⟨b.cert,v.path,refl _,?_,fun i e => (r.lookup _ (mem i e)).projects,
    fun i e => (r.lookup _ (mem i e)).ask_node,?_,?_⟩
  · intro i e
    have j := (r.lookup _ (mem i e)).run
    rwa [v.path.depth_eq] at j
  · intro i e
    have a := ((at_level d v e).safe (safe_tail d v h e)).2.2.2.2
    rw [yesWord,v.path.1.cut_cut (down _) e,v.path.depth_eq] at a
    rw [r.graph.get (mem i e)]
    exact a
  intro i j e l
  have a := r.coherent _ _ (mem i e) (mem j (ll e l)) (path_order v.path l)
  rwa [v.path.depth_eq] at a

theorem lock_chain (d : FiniteSwitch c k s A z a Q w f B F X G t L J H) (v : Through T k f J p)
    (e : finish k ≤ n) (h : Locked T P k Q (cut p n)) :
    let b := Negative.witness T P k (cut p n)
    let m := Negative.first T P k (cut p n)
    let U := Negative.lifts T k w b
    Negative.Origin c k s z a Q w f m b ∧ Chain c k s z p U m := by
  obtain ⟨o,r,_⟩ := (at_level d v e).locked h
  have b := (Negative.first_spec h.1).1.2.1
  rw [v.path.depth_eq] at b
  have cutb : cut p (Negative.first T P k (cut p n)) = Negative.witness T P k (cut p n) :=
    (v.path.1.cut_cut (down n) b).symm
  have mem (i) (l : Negative.first T P k (cut p n) ≤ i) :
      M.mem (cut p i) (Negative.cone T (Negative.witness T P k (cut p n))) := by
    have y := path_order v.path l
    rw [cutb] at y
    exact (Negative.mem_cone _ _ _).mpr ⟨v.path.2 i,y⟩
  have first := (at_level d v o.found.long).good
  have hb : Locked T P k Q (cut p (Negative.first T P k (cut p n))) := by
    apply (first.exact d.policy.setup.region).2.2.mpr
    apply (hit_iff first.1 first.2.2.1).mpr
    rw [cutb]
    exact o.found.miss
  refine ⟨o,v.path,o.found.long,?_,fun i l => (r.lookup _ (mem i l)).projects,
    fun i l => (r.lookup _ (mem i l)).ask_node,?_,?_⟩
  · intro i l
    have j := (r.lookup _ (mem i l)).run
    rwa [v.path.depth_eq] at j
  · intro i l
    obtain ⟨t,_,_⟩ := d.permanent _ (trace_cut d v (ll (le_of_lt (later _)) o.found.long))
      hb _ (v.path.2 i) (path_order v.path l)
    have y := d.policy.negative_agree ((d.domain _).mp
      (trace_cut d v (ll (le_of_lt (later _)) (ll o.found.long l)))) t
    rw [noWord,(r.lookup _ (mem i l)).selected,v.path.depth_eq] at y
    rw [r.lift_graph.get (mem i l)]
    exact y
  intro i j l a
  have h' := (r.coherent _ (mem i l) _ (v.path.2 j) (path_order v.path a)).lower
  rwa [v.path.depth_eq] at h'

end IU8111DC.TreeGame.Challenge.Zero
