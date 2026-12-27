import I8111Natural

/-! The strategy at a stabilized coordinate is forced by the corresponding node projection. The earlier coordinates are its images under the bonding levels. -/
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


def StrategyAt (A : M.obj) (r : Prop) (n i : N M) := Legal (stage A i) r n.v
def downAt (A : M.obj) (r : Prop) (n i : N M) (s : M.obj) := send (bonding A r i) n s
def Prescribed (T₀ : Tree M) (A : M.obj) (r : Prop) (k n : N M) (s : M.obj) (i : N M) (t : M.obj) :=
  StrategyAt A r n i t ∧ (n ≤ plus k i → Natural T₀ r (coord A i) n s t)

def Transports (T₀ : Tree M) (A : M.obj) (r : Prop) (k n : N M) (s : M.obj) :=
  Thread (Prescribed T₀ A r k n s) (downAt A r n)

theorem downD (A : M.obj) (r : Prop) (n : N M) : Operation M (downAt A r n) :=
  fun i x => sendD (bondingD A r i) (Num.const n) x

theorem prescribedD (T₀ : Tree M) (A : M.obj) (r : Prop) (k : N M)
    (a : Num C i) (b : V C u) (m : Num C ι) (t : V C v) :
    D C (fun j => Prescribed T₀ A r k (i j) (u j) (ι j) (v j)) :=
  ((stageD A m).legal r a.v t).and
    ((a.le ((Num.const k).add m)).imp (naturalD T₀ r (coordD A m) a b t))

theorem transportsD (T₀ : Tree M) (A : M.obj) (r : Prop) (k : N M)
    (a : Num C i) (b : V C u) (t : V C v) :
    D C (fun j => Transports T₀ A r k (i j) (u j) (v j)) := by
  apply D.and
  · unfold ExactSeq; fo
  apply D.allN
  let m := Num.norm (V.last C)
  exact (prescribedD T₀ A r k a.up b.up m (t.up.rd m.v)).and
    ((sendD (bondingD A r m) a.up (t.up.rd m.s.v)).eq (t.up.rd m.v))

theorem prescribed_lower (v : Legal (limit sys ac) r n.v s) (i : N M)
    (b : Prescribed (limit sys ac) A r k n s (S i) t) :
    Prescribed (limit sys ac) A r k n s i (downAt A r n i t) := by
  refine ⟨(sys.levels r i).legal b.1,fun l z h => ?_⟩
  obtain ⟨d,a,e,f⟩ := sys.linked i
  have u := ((turns_iff _ _ _ _).mp h).1
  have t' := coordinate sys ac (S i)
  have m := a.2 r n l t b.1 _ (projected_turn t' h)
  rw [t'.length _ u,← e,← f] at m
  rw [← compatible sys i (v.2 _ h),b.2 (ll l (monoR _ (le_of_lt (next i)))) _ h,m,
    compatible sys i u]
  rfl

theorem prescribed_unique (sys : System T k E A) (ac : Brief824.Relative.choice M.toSets)
    (e : n ≤ plus k m) (a : Prescribed (limit sys ac) A r k n s m t)
    (b : Prescribed (limit sys ac) A r k n s m h) : t = h :=
  natural_unique (coordinate sys ac m) (coord_inverse sys ac m) e a.1 b.1 (a.2 e) (b.2 e)

theorem prescribed_exists (v : Legal (limit sys ac) r n.v s) (e : n ≤ plus k m) :
    ∃ t, Prescribed (limit sys ac) A r k n s m t := by
  obtain ⟨t,u,f⟩ := natural_exists (coordinate sys ac m) (coord_inverse sys ac m) e v
  exact ⟨t,u,fun _ => f⟩

theorem strategies_diagram (v : Legal (limit sys ac) r n.v s) :
    Diagram (Prescribed (limit sys ac) A r k n s) (downAt A r n) n := by
  refine ⟨fun i t => prescribedD _ _ _ _ (Num.const n) (V.const s) i t,
    downD _ _ _,fun i _ => prescribed_lower v i,?_⟩
  intro i u x t
  have l := ll u (leQ k i)
  have j := ll l (monoR k (le_of_lt (next i)))
  obtain ⟨z,p⟩ := prescribed_exists v j
  exact ⟨_,p,prescribed_unique sys ac l (prescribed_lower v i p) t,
    fun _ w _ => prescribed_unique sys ac j w p⟩

def bundle (T₀ : Tree M) (A : M.obj) (r : Prop) (k n : N M) (s : M.obj) :=
  pick M.empty (Transports T₀ A r k n s)

theorem bundleD (T₀ : Tree M) (A : M.obj) (r : Prop) (k : N M) (m : Num C i) (x : V C u) :
    V C (fun j => bundle T₀ A r k (i j) (u j)) :=
  V.pick (r:=fun j => Transports T₀ A r k (i j) (u j)) (V.const _)
    (transportsD _ _ _ _ m.up x.up (V.last _))

theorem transports (v : Legal (limit sys ac) r n.v s) :
    Transports (limit sys ac) A r k n s (bundle (limit sys ac) A r k n s) := by
  obtain ⟨_,e⟩ := prescribed_exists v (leQ k n)
  obtain ⟨b,t,_⟩ := (strategies_diagram v).through ac (refl n) e
  have u (y) (h : Transports (limit sys ac) A r k n s y) : y = b :=
    (strategies_diagram v).ext (refl n) h t
      (prescribed_unique sys ac (leQ k n) (h.2 n).1 (t.2 n).1)
  rw [bundle,pick_spec (p:=Transports (limit sys ac) A r k n s) t u]
  exact t

end IU8111DC.TreeGame.Challenge.Tower
