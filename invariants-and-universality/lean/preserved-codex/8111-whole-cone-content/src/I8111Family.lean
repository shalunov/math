import I8111Consistent

/-! Whole strategies are compatible, and actual adhering plays lift by internal dependent choice through the given covers. -/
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


def forwarded (T₀ : Tree M) (A : M.obj) (r : Prop) (k : N M) (s : M.obj) (i : N M) :=
  whole T₀ (stage A i) r (systemMap T₀ A r k i) s

theorem forwardedD (T₀ : Tree M) (A : M.obj) (r : Prop) (k : N M) (s : M.obj) (m : Num C i) :
    V C (fun j => forwarded T₀ A r k s (i j)) :=
  (TV.fixed T₀).whole (stageD A m) r (systemMapD _ _ _ _ m) (V.const _)

theorem whole_legal (v : Strategy (limit sys ac) r s) (i : N M) :
    Strategy (stage A i) r (forwarded (limit sys ac) A r k s i) :=
  (system_levels sys ac r i).whole_legal v

theorem whole_compatible (v : Strategy (limit sys ac) r s) (i : N M) :
    whole (stage A (S i)) (stage A i) r (bonding A r i)
      (forwarded (limit sys ac) A r k s (S i)) = forwarded (limit sys ac) A r k s i := by
  apply strategy_ext ((sys.levels r i).whole_legal (whole_legal v _)) (whole_legal v i)
  intro n
  rw [(sys.levels r i).readback (whole_legal v _)]
  unfold forwarded
  rw [(system_levels sys ac r _).readback v,(system_levels sys ac r _).readback v,
    system_send (Legal.trimmed v (down n)),system_send (Legal.trimmed v (down n))]
  exact ((transports (Legal.trimmed v (down n))).2 i).2

def FollowAt (T₀ : Tree M) (A : M.obj) (r : Prop) (k : N M) (s : M.obj) (i : N M) (q : M.obj) :=
  Path (stage A i) q ∧ Follows M r (forwarded T₀ A r k s i) q

theorem followD (T₀ : Tree M) (A : M.obj) (r : Prop) (k : N M) (s : M.obj) :
    Test M (FollowAt T₀ A r k s) :=
  fun i q => ((stageD A i).path q).and (obeysD r (forwardedD T₀ A r k s i) q (V.const _))

theorem whole_thread (v : Strategy (limit sys ac) r s)
    (a : FollowAt (limit sys ac) A r k s 0 p) :
    ∃ b, Thread (FollowAt (limit sys ac) A r k s) (fun i => project M (arrow A i)) b ∧ atRow b 0 = p := by
  have t (i : N M) (y) (u : FollowAt (limit sys ac) A r k s i y) :
      ∃ z, project M (arrow A i) z = y ∧ FollowAt (limit sys ac) A r k s (S i) z := by
    obtain ⟨d,_,e,j⟩ := sys.linked i
    have h := whole_compatible v i
    rw [j] at h
    have q := u.2
    rw [← h] at q
    obtain ⟨z,b,l,w⟩ := d.lift _ _ (whole_legal v (S i)) y u.1 q
    exact ⟨z,by rw [e]; exact w,b,l⟩
  obtain ⟨b,e,h,d⟩ := dependent (R:=fun i y z => project M (arrow A i) z = y) ac
    (followD _ _ _ _ _) (fun i y z => (projectedD (arrowD _ i) z).eq y) a t
  exact ⟨b,⟨e,fun i => d i⟩,h⟩

end IU8111DC.TreeGame.Challenge.Tower
