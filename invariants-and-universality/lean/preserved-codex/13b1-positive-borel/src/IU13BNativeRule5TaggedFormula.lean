import SharpRelativization
import IU13BNativeScopedTaggedRead
import IU13BNativeRule6Assignments

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

abbrev Local := (V : ZFCModel.{0}) → V.obj → (Nat → V.obj) → Prop
def Compiles (P : Local) :=
  ∃ φ, ∀ V : ZFCModel.{0}, ∀ H, V.isTrans H → ∀ r : Nat → V.obj,
    (∀ n, V.mem (r n) H) → (sharpClassSat V.mem (fun x => V.mem x H) r φ ↔ P V H r)

variable {P Q : Local}
private theorem cmem (i j : Nat) : Compiles (fun V _ r => V.mem (r i) (r j)) :=
  ⟨.mem i j,fun _ _ _ _ _ => Iff.rfl⟩
private theorem ceq (i j : Nat) : Compiles (fun _ _ r => r i = r j) :=
  ⟨.eq i j,fun _ _ _ _ _ => Iff.rfl⟩
private theorem cimp (a : Compiles P) (b : Compiles Q) :
    Compiles (fun V H r => P V H r → Q V H r) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨.imp p q,fun V H tr r m => imp_congr (hp V H tr r m) (hq V H tr r m)⟩
private theorem cnot (a : Compiles P) : Compiles (fun V H r => ¬P V H r) :=
  cimp a (Q := fun _ _ _ => False) ⟨.bot,fun _ _ _ _ _ => Iff.rfl⟩
private theorem changeCode (a : Compiles P)
    (e : ∀ V H r, P V H r ↔ Q V H r) : Compiles Q := by
  obtain ⟨p,hp⟩ := a
  exact ⟨p,fun V H tr r m => (hp V H tr r m).trans (e V H r)⟩
private theorem cand (a : Compiles P) (b : Compiles Q) :
    Compiles (fun V H r => P V H r ∧ Q V H r) := by
  apply changeCode (cnot (cimp a (cnot b)))
  exact fun _ _ _ => ⟨fun h => ⟨Classical.byContradiction (fun n => h (fun x _ => n x)),
    Classical.byContradiction (fun n => h (fun _ y => n y))⟩,fun h k => k h.1 h.2⟩
private theorem cor (a : Compiles P) (b : Compiles Q) :
    Compiles (fun V H r => P V H r ∨ Q V H r) := by
  apply changeCode (cimp (cnot a) b)
  intro V H r
  exact ⟨fun h => (Classical.em (P V H r)).elim Or.inl (fun n => .inr (h n)),
    fun h n => h.elim (fun p => (n p).elim) id⟩
private theorem ball (i : Nat) (a : Compiles P) :
    Compiles (fun V H r => ∀ x, V.mem x (r i) → P V H (push x r)) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨.all (.imp (.mem 0 (i+1)) p),?_⟩
  intro V H tr r m
  have read (x : V.obj) (xh : V.mem x H) :=
    hp V H tr (push x r) (by rintro (_|n); exact xh; exact m n)
  exact ⟨fun h x xi => (read _ (tr _ (m i) _ xi)).mp (h x (tr _ (m i) _ xi) xi),
    fun h x xh xi => (read x xh).mpr (h _ xi)⟩
private theorem bex (i : Nat) (a : Compiles P) :
    Compiles (fun V H r => ∃ x, V.mem x (r i) ∧ P V H (push x r)) := by
  apply changeCode (cnot (ball i (cnot a)))
  exact fun _ _ _ => ⟨fun h => Classical.byContradiction (fun n =>
    h (fun x m p => n ⟨x,m,p⟩)),fun ⟨x,m,p⟩ h => h x m p⟩
private theorem cpair (z x y : Nat) :
    Compiles (fun V _ r => r z = V.pair (r x) (r y)) := by
  apply changeCode (cand (cmem x z) (cand (cmem y z)
    (ball z (cor (ceq 0 (x+1)) (ceq 0 (y+1))))))
  intro V H r
  constructor
  · rintro ⟨a,b,f⟩
    change ∀ u, V.mem u (r z) → u = r x ∨ u = r y at f
    apply V.laws.ext
    intro u
    exact (Iff.intro (f u) (fun h => h.elim (fun e => e.symm ▸ a)
      (fun e => e.symm ▸ b))).trans (V.laws.pair_spec _ _ _).symm
  · intro eq
    exact ⟨eq.symm ▸ (V.laws.pair_spec _ _ _).mpr (.inl rfl),
      eq.symm ▸ (V.laws.pair_spec _ _ _).mpr (.inr rfl),
      fun x hx => (V.laws.pair_spec _ _ _).mp (eq ▸ hx)⟩
private theorem cordered (z x y : Nat) :
    Compiles (fun V _ r => r z = V.ordered (r x) (r y)) := by
  apply changeCode (bex z (bex (z+1) (cand (cpair 1 (x+2) (x+2))
    (cand (cpair 0 (x+2) (y+2)) (cpair (z+2) 1 0)))))
  intro V H r
  change (∃ a, V.mem a (r z) ∧ ∃ b, V.mem b (r z) ∧ a = V.singleton (r x) ∧
    b = V.pair (r x) (r y) ∧ r z = V.pair a b) ↔ _
  exact ⟨by rintro ⟨_,_,_,_,rfl,rfl,h⟩; exact h,fun eq =>
    ⟨_,eq.symm ▸ (V.laws.pair_spec _ _ _).mpr (.inl rfl),
     _,eq.symm ▸ (V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl,rfl,eq⟩⟩

/-- Compile the bounded inequalities and tagged members separately.
All existential witnesses live in the represented set, so the code
also works with a transitive successor scope. -/
theorem tagged_slot_formula (Small Zero One i x p : Nat) :
    Compiles (fun V _ r => ScopedTaggedSlot V (r Small) (r Zero) (r One) (r i) (r x) (r p)) := by
  have val := cand (cmem 0 (x+1)) (cnot (cmem 0 (Small+1)))
  have mark := cordered 0 (i+1) (Zero+1)
  have tagged := bex (x+1) (cand (cmem 0 (Small+2)) (cordered 1 0 (One+2)))
  have read := ball p (cor val (cor mark tagged))
  have kept := ball x (cimp (cnot (cmem 0 (Small+1))) (cmem 0 (p+1)))
  have allTags := ball x (cimp (cmem 0 (Small+1))
    (bex (p+1) (cordered 0 1 (One+2))))
  exact changeCode (cand read (cand kept (cand (bex p mark) allTags)))
    (fun _ _ _ => Iff.rfl)

theorem tagged_read_formula (Small Zero One t i x : Nat) :
    Compiles (fun V _ r => ScopedTaggedRead V (r Small) (r Zero) (r One) (r t) (r i) (r x)) :=
  changeCode (bex t
    (tagged_slot_formula (Small+1) (Zero+1) (One+1) (i+1) (x+1) 0))
    (fun _ _ _ => Iff.rfl)

/-- One bounded formula reads all retained slots at every moving rank.
The upper environment h is the actual Claim 6.5 assignment. Only
the six displayed parameters of the decoder enter its interpretation.
Neither graph h nor the padded graph a is quantified over in U. -/
theorem moving_tuple_decoder
    {θ W β k Tree f Γ h : V.obj}
    (o : V.Ordinal θ)
    (levels : (∃ B, V.Map W (V.succ θ) B) ∧
      ∀ a, V.mem a (V.succ θ) → ∀ x,
        V.mem x (V.app W a) ↔ ∃ b, V.mem b a ∧ V.sub x (V.app W b))
    (bt : V.mem (V.succ β) (V.succ θ)) (wb : V.mem V.omega β)
    (kw : V.mem k V.omega) (fm : V.Map f k Γ)
    (hm : V.Map h V.omega (V.app W (V.succ β))) (tu : NativeRule6Tuple V Tree f k β h)
    (tree : V.mem Tree (V.app W β))
    (pairs : ∀ j, V.mem j k → V.mem (V.ordered j (V.app f j)) (V.app W β)) :
    let U := V.app W (V.succ β)
    let q := V.succ k
    ∃ a t φ, NativePaddedDcpPrefix V (V.app W β) V.omega V.empty q h a ∧
      V.mem t U ∧
      (∀ i, V.mem i q → V.app a i = V.app h i) ∧
      ∀ i x, V.mem i V.omega → V.mem x (V.app W β) →
        let r := push (V.app W V.omega) (push V.empty (push V.one (push t (push i (V.env x)))))
        (sharpClassSat V.mem (fun y => V.mem y U) r φ ↔
          (V.mem i q ∧ V.atPair h i x) ∨ (¬ V.mem i q ∧ x = V.empty)) := by
  intro U q
  obtain ⟨tr,sub,small,nat⟩ := native_moving_scope_bounds o levels bt wb
  have zl := nat _ V.laws.infinity.1.1
  have zu := sub _ zl
  have incl := V.omega_ord.1 _ (V.laws.infinity.1.2 _ kw)
  obtain ⟨a,cut,prior,_⟩ := native_moving_dcp_assignment incl hm zl zu
    (native_rule6_kept_values kw fm hm tu tree pairs)
  obtain ⟨t,tU,read⟩ := native_scoped_moving_rank_tags o levels bt wb cut.1
  obtain ⟨φ,sat⟩ := tagged_read_formula 0 1 2 3 4 5
  refine ⟨a,t,φ,cut,tU,prior,?_⟩
  intro i x iw xl r
  have rr : ∀ j, V.mem (r j) U := by
    rintro (_|_|_|_|_|j)
    · exact small
    · exact zu
    · exact sub _ (nat _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
    · exact tU
    · exact sub _ (nat _ iw)
    · exact sub _ xl
  refine (sat V U tr r rr).trans ?_
  change ScopedTaggedRead V (V.app W V.omega) V.empty V.one t i x ↔ _
  have same : ScopedTaggedRead V (V.app W V.omega) V.empty V.one t i x ↔ x = V.app a i :=
    Iff.trans (exists_congr fun _ => and_congr_right fun _ => native_bounded_tagged_slot_iff)
      (read _ _ iw xl).symm
  rw [same]
  by_cases iq : V.mem i q
  · rw [prior _ iq]
    exact ⟨fun e => .inl ⟨iq,e.symm ▸ (hm.2 _ iw).2⟩,
      fun e => e.elim (fun u => (map_at hm u.2).symm) (fun u => (u.1 iq).elim)⟩
  · rw [map_at cut.1 (cut.2.2 _ iw iq)]
    exact ⟨fun e => .inr ⟨iq,e⟩,fun e => e.elim (fun u => (iq u.1).elim) And.right⟩

end IU13B1.RankClock.Rule5
