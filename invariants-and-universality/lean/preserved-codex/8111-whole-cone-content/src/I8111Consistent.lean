import I8111Transport

/-! Coherence on restriction follows from uniqueness at a sufficiently late common coordinate followed by internal downward induction. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Tower
universe u
variable {M : Model.{u}}
open Classical Internal
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M} {ι : Γ → N M}
variable {E Z : M.obj}

variable {Φ : N M → M.obj → Prop} {π : N M → M.obj → M.obj}

variable {ac : Brief824.Relative.choice M.toSets} {sys : System T k E A}


theorem natural_trim (a : Projection T T₀ G) (b : Natural T r G n s t) (l : m ≤ n) :
    Natural T r G m (trim T r s m) (trim T₀ r t m) := by
  intro z h
  rw [trim_get _ h,trim_get _ (projected_turn a h)]
  exact b _ (turns_sub T r (sub_of_le l) _ h)

theorem Transports.plain {T₀ : Tree M} (b : Transports T₀ A r k n s t) :
    Thread (StrategyAt A r n) (downAt A r n) t :=
  ⟨b.1,fun i => ⟨(b.2 i).1.1,(b.2 i).2⟩⟩

theorem bundle_trim (v : Legal (limit sys ac) r n.v s) (l : m ≤ n) (i : N M) :
    trim (stage A i) r (atRow (bundle (limit sys ac) A r k n s) i) m =
      atRow (bundle (limit sys ac) A r k m (trim (limit sys ac) r s m)) i := by
  let B := bundle (limit sys ac) A r k n s
  have a : Transports (limit sys ac) A r k n s B := transports v
  have b := transports (v.trimmed (sub_of_le l))
  obtain ⟨g,t,e⟩ := exact_seq (f:=fun j => trim (stage A j) r (atRow B j) m)
    ((stageD A (Num.norm (V.root M))).trim r (atD B (Num.norm (V.root M))) (Num.const m))
  have q (j : N M) : atRow g j = trim (stage A j) r (atRow B j) m := e j
  have w : Thread (StrategyAt A r m) (downAt A r m) g := by
    refine ⟨t,fun j => ?_⟩
    rw [Along,q,q]
    refine ⟨Legal.trimmed (a.2 j).1.1 (sub_of_le l),?_⟩
    have p := (sys.levels r j).coherent n _ (a.2 (S j)).1.1 m l
    have u : send (bonding A r j) n (atRow B (S j)) = atRow B j := (a.2 j).2
    rw [u] at p
    exact p.symm
  have r' : n ≤ plus k (plus n i) := ll (leP _ _) (leQ _ _)
  change trim (stage A i) r (atRow B i) m = _
  rw [← q]
  refine w.down b.plain ?_ (leQ n i)
  have p := (a.2 (plus n i)).1
  have h := (b.2 (plus n i)).1
  rw [q]
  exact natural_unique (coordinate sys ac _) (coord_inverse sys ac _) (ll l r')
    (Legal.trimmed p.1 (sub_of_le l)) h.1 (natural_trim (coordinate sys ac _) (p.2 r') l) (h.2 (ll l r'))

def sendTo (T₀ : Tree M) (A : M.obj) (r : Prop) (k i n : N M) (s : M.obj) :=
  atRow (bundle T₀ A r k n s) i
def systemMap (T₀ : Tree M) (A : M.obj) (r : Prop) (k i : N M) :=
  rows M (fun n => draw M (stock T₀ r n.v) (sendTo T₀ A r k i n))

theorem systemMapD (T₀ : Tree M) (A : M.obj) (r : Prop) (k : N M) (m : Num C i) :
    V C (fun j => systemMap T₀ A r k (i j)) := by
  let l := Num.norm (V.last C)
  unfold systemMap rows
  exact drawD (F:=fun j z => draw M (stock T₀ r (asN M z).v) (sendTo T₀ A r k (i j) (asN M z))) (V.const M.omega) (drawD (F:=fun j : Γ × M.obj => sendTo T₀ A r k (i j.1) (asN M j.2)) (stockD T₀ r l.v)
    ((bundleD T₀ A r k l.up (V.last _)).rd m.up.up.v))

theorem systemRows (T₀ : Tree M) (A : M.obj) (r : Prop) (k i : N M) :
    Exact M M.omega (read M (systemMap T₀ A r k i)) (systemMap T₀ A r k i) ∧
    ∀ n : N M, read M (systemMap T₀ A r k i) n.v =
      draw M (stock T₀ r n.v) (sendTo T₀ A r k i n) := by
  apply rows_spec (F:=fun n => draw M (stock T₀ r n.v) (sendTo T₀ A r k i n))
  let l := Num.norm (V.root M)
  exact drawD (F:=fun z => sendTo T₀ A r k i (asN M z)) (stockD T₀ r l.v)
    ((bundleD T₀ A r k l.up (V.last _)).rd (V.const i.v))

theorem systemExact (T₀ : Tree M) (A : M.obj) (r : Prop) (k i n : N M) :
    Exact M (stock T₀ r n.v) (sendTo T₀ A r k i n) (read M (systemMap T₀ A r k i) n.v) := by
  rw [(systemRows _ _ _ _ _).2]
  exact draw_spec _ ((bundleD T₀ A r k (Num.const n) (V.root M)).rd (V.const i.v))

theorem system_send (v : Legal T₀ r n.v s) (A : M.obj) (k i : N M) :
    send (systemMap T₀ A r k i) n s = atRow (bundle T₀ A r k n s) i :=
  (systemExact _ _ _ _ _ _).get ((stock_iff _ _ _ _).mpr v)

theorem system_levels (sys : System T k E A) (ac : Brief824.Relative.choice M.toSets) (r : Prop) (i : N M) :
    Levels (limit sys ac) (stage A i) r (systemMap (limit sys ac) A r k i) := by
  refine ⟨(systemRows _ _ _ _ _).1,fun n => (systemExact _ _ _ _ _ _).maps ?_,?_⟩
  · intro s h
    have a : Legal (limit sys ac) r n.v s := (stock_iff _ _ _ _).mp h
    exact (stock_iff _ _ _ _).mpr (((transports a).2 i).1.1)
  intro n s v m l
  rw [system_send v,system_send (v.trimmed (sub_of_le l))]
  exact bundle_trim v l i

end IU8111DC.TreeGame.Challenge.Tower
