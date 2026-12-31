import CohenInternal.Simulation
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}

def both (e d : N M) (V B G : Real M) (k j h : N M) (r : Real M) :=
  trial e V B k h r ∧ trial d V G j h r

theorem bothR (e d : N M) (V B G : Real M) (k j h : N M) :
    Region M (both e d V B G k j h) :=
  fun x => (trialR e V B k h x).and (trialR d V G j h x)

theorem bothL (e d : N M) (V B G : Real M) (k j h : N M) :
    Local h (both e d V B G k j h) :=
  fun _ _ a q => ⟨trialL _ _ _ _ _ _ _ a q.1,trialL _ _ _ _ _ _ _ a q.2⟩

def testBound (e d : N M) (V B G : Real M) (l k j t h : N M) :=
  stretch (size (trial e V B k t) t) h ≤ stretch (stretch (size (both e d V B G k j h) h) t) l

def share (e d : N M) (V B G : Real M) (l k j : N M) :=
  ∀ t, ∃ h, testBound e d V B G l k j t h

theorem testBound.grow (a : testBound e d V B G l k j t h) (b : h ≤ n) :
    testBound e d V B G l k j t n := by
  obtain ⟨m,rfl⟩ := apart b
  have z := size_mono (bothR e d V B G k j h) (bothR e d V B G k j (plus h m)) (plus h m)
    (fun _ r => ⟨writes.grow r.1 b,writes.grow r.2 b⟩)
  rw [size_scale (bothR _ _ _ _ _ _ _ _) (bothL _ _ _ _ _ _ _ _)] at z
  have v := stretch_mono m a
  rw [stretch_swap _ l m,stretch_swap _ t m] at v
  unfold testBound
  rw [stretch_assoc]
  exact ll v (stretch_mono _ (stretch_mono _ z))

theorem share.change (a : share e d V B G l k j) (b : Agree G y j) :
    share e d V B y l k j := by
  intro t
  obtain ⟨h,g⟩ := a t
  have z := size_mono (bothR e d V B G k j h) (bothR e d V B y k j h) h
    (fun _ r => ⟨r.1,writes.change r.2 b⟩)
  exact ⟨h,ll g (stretch_mono _ (stretch_mono _ z))⟩

theorem share.shorter (a : share e d V B G l k j) (b : m ≤ j) :
    share e d V B G l k m := by
  intro t
  obtain ⟨h,g⟩ := a t
  have z := size_mono (bothR e d V B G k j h) (bothR e d V B G k m h) h
    (fun _ r => ⟨r.1,fun i hi => r.2 i (tll hi b)⟩)
  exact ⟨h,ll g (stretch_mono _ (stretch_mono _ z))⟩

theorem both_split (e d : N M) (V B : Real M) (k h : N M)
    (b : m ≤ j) (u : Agree y G m) (ne : ¬Agree y G j) :
    plus (size (both e d V B y k j h) h) (size (both e d V B G k j h) h) ≤
      size (both e d V B G k m h) h := by
  let P := both e d V B y k j h
  let Q := both e d V B G k j h
  let U (z : Real M) := P z ∨ Q z
  have p : Region M P := bothR _ _ _ _ _ _ _ _
  have q : Region M Q := bothR _ _ _ _ _ _ _ _
  have r : Region M U := fun x => (p x).or (q x)
  have dis (z) (a : P z) (b : Q z) : False :=
    ne fun i hi => out_definite (a.2 i hi) (b.2 i hi)
  have eq : size U h = plus (size P h) (size Q h) :=
    size_add p q (bothL _ _ _ _ _ _ _ _) dis (fun _ => Iff.rfl)
  apply ll (Or.inl eq.symm)
  apply size_mono r (bothR _ _ _ _ _ _ _ _)
  rintro _ (a|a)
  · exact ⟨a.1,writes.change (k:=m) (fun i hi => a.2 i (tll hi b)) u⟩
  exact ⟨a.1,fun i hi => a.2 i (tll hi b)⟩

theorem combined (b : m ≤ j) (u : Agree y G m) (ne : ¬Agree y G j)
    (a : share e d V B y l k j) (g : share e d V B G l k j) (t : N M) :
    ∃ h, stretch (stretch (size (trial e V B k t) t) h) 1 ≤
      stretch (stretch (size (both e d V B G k m h) h) t) l := by
  obtain ⟨r,p⟩ := a t
  obtain ⟨s,q⟩ := g t
  refine ⟨plus r s,?_⟩
  have v := stretch_mono l (stretch_mono t (both_split e d V B k (plus r s) b u ne))
  rw [stretch_add,stretch_add] at v
  rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_zero]
  exact ll (sum_mono (p.grow (leP _ _)) (q.grow (leQ _ _))) v

theorem share_double (b : m ≤ j) (u : Agree y G m) (ne : ¬Agree y G j)
    (a : share e d V B y (S l) k j) (g : share e d V B G (S l) k j) :
    share e d V B G l k m := by
  intro t
  obtain ⟨h,v⟩ := combined b u ne a g t
  refine ⟨h,cancel_stretch (n:=1) ?_⟩
  rw [show (1:N M) = S 0 from rfl,stretch_s _ 0,stretch_zero,stretch_s _ 0,stretch_zero]
  rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_zero,stretch_s] at v
  exact v


theorem realized_grid (v : Runs e (join V s) B) (k : N M) :
    ∃ i p t, 1 ≤ p ∧ reaches e V B i p k t ∧ ∀ h, ¬reaches e V B i (S p) k h := by
  obtain ⟨i,w⟩ := Runs.prefix v k
  have l : 1 ≤ size (trial e V B k i) i := by
    have a : Card (fun z => z = Cyl s i) 1 := Card.one fun _ => Iff.rfl
    exact a.subset (size_card (trialR _ _ _ _ _) _) fun _ q => ⟨s,q,w⟩
  let T (p : N M) := ∃ h, reaches e V B i p k h
  have one : T 1 := ⟨i,stretch_mono i l⟩
  have d : LocalPred M T := by
    have d := reachesPC e i (join_l V B) (Digits.fixed (join_r V B)) ident.left (kon k) ident.right
    intro Γ A j g
    apply D.exN
    exact (d.localPred (g.up.cp (Num.norm (IU823FO.V.last _)))).congr
      fun _ => by simp only [lo_cp,hi_cp]
  have b : Bounded T := ⟨S (pow i),fun _ ⟨_,h⟩ => ltS.mpr h.bound⟩
  have z : T 0 := ⟨0,by unfold reaches;rw [zero_stretch];exact zle _⟩
  obtain ⟨p,⟨t,a⟩,u⟩ := max_index d z b
  have pos : 1 ≤ p := by
    rcases casesN p with rfl|⟨p,rfl⟩
    · exact (u one).elim
    exact Sle.mpr (ltS.mpr (zle _))
  exact ⟨i,p,t,pos,a,fun h q => u ⟨h,q⟩⟩

theorem full_unique (v : Runs e (join V s) B)
    (a : share e d V B y 0 k j) (g : share e d V B G 0 k j) : Agree y G j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,p,t,pos,h,cap⟩ := realized_grid v k
  obtain ⟨q,b⟩ := combined (zle _) (fun _ l => (nlt (zle _) l).elim) ne a g t
  apply cap q
  have le : S p ≤ plus p p := by
    have f := monoR p pos
    rw [show (1:N M) = S 0 from rfl,ps,p0] at f
    exact f
  have x := stretch_mono t le
  rw [stretch_add] at x
  have z := stretch_mono q (ll x (sum_mono h h))
  rw [← stretch_add,stretch_swap (plus _ _)] at z
  rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_zero,← stretch_add,stretch_zero] at b
  have m := size_mono (bothR e d V B G k 0 q) (trialR e V B k q) q (fun _ a => a.1)
  apply cancel_stretch (n:=t)
  rw [stretch_swap (S p),stretch_swap (size _ _)]
  exact ll z (stretch_mono i (ll b (stretch_mono t m)))

end CohenInternal
