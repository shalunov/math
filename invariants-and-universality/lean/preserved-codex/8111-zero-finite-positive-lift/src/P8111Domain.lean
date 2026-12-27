import P8111Lift

/-! The lift domain is exactly the safe extensions of the actual reply. Lookup and restriction at ordered internal lengths. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Positive
universe u
variable {M : Model.{u}}
open Classical Reachability
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def domain (T : Tree M) (b R : M.obj) := Chart.part M R (Below T b)

theorem mem_domain (T : Tree M) (b R h : M.obj) :
    M.mem h (domain T b R) ↔ M.mem h R ∧ Below T b h :=
  Chart.part_spec (belowD T (V.const b) (V.root M)) h

theorem safe_iff (T : Tree M) (k : N M) (Q b X h : M.obj) :
    M.mem h (domain T b (defense T k Q b X)) ↔
      M.mem h Q ∧ Below T b h ∧ Clear T k X h := by
  rw [mem_domain,defense_iff,mem_res]
  exact ⟨fun ⟨⟨⟨u,_⟩,d⟩,v⟩ => ⟨u,v,d⟩,fun ⟨u,v,d⟩ => ⟨⟨⟨u,.inl v⟩,d⟩,v⟩⟩

theorem unsafe_excluded (u : M.mem h Q) (q : Pruned T Q)
    (v : Below T g h) (e : ¬Clear T k X g) (b : M.obj) :
    ¬M.mem h (domain T b (defense T k Q b X)) := by
  intro d
  have j := ((safe_iff _ _ _ _ _ _).mp d).2.2.initial (q.sub _ u) v.1
  rw [v.2] at j
  exact e j

def lifts (T : Tree M) (k : N M) (w b R : M.obj) :=
  draw M (domain T b R) (word T k w b R)

theorem lifts_exact (T : Tree M) (k : N M) (w b R : M.obj) :
    Exact M (domain T b R) (word T k w b R) (lifts T k w b R) :=
  draw_spec _ (wordD T k w b R (V.root M))

theorem Origin.lookup (o : Origin c k s z a Q w f b R) (v : M.mem h (domain T b R)) :
    Lifted c k s z a Q w f b R h (read M (lifts T k w b R) h) := by
  obtain ⟨u,l⟩ := (mem_domain _ _ _ _).mp v
  rw [(lifts_exact _ _ _ _ _).get v]
  exact o.lifted u l

theorem Origin.cut_in (o : Origin c k s z a Q w f b R)
    (v : M.mem h (domain T b R)) (d : finish k ≤ n) (e : n ≤ depth T h) :
    M.mem (cut h n) (domain T b R) := by
  obtain ⟨u,l⟩ := (mem_domain _ _ _ _).mp v
  have y := o.pruned.sub _ u
  exact (mem_domain _ _ _ _).mpr ⟨o.pruned.closed h u _ e,common l (initial y e) y
    (by rw [o.length,dcut y e]; exact d)⟩

theorem Origin.two_cuts (o : Origin c k s z a Q w f b R)
    (v : M.mem h (domain T b R)) (d : finish k ≤ n) (e : n ≤ l) (r : l ≤ depth T h) :
    cut (read M (lifts T k w b R) (cut h l)) n = read M (lifts T k w b R) (cut h n) := by
  have u := o.pruned.sub _ ((mem_domain _ _ _ _).mp v).1
  have j := o.lookup (o.cut_in v d (ll e r))
  have t := j.truncate (o.lookup (o.cut_in v (ll d e) r)) (Negative.ordered_cuts u e r)
  rwa [dcut u (ll e r)] at t

end IU8111DC.TreeGame.Challenge.Positive
