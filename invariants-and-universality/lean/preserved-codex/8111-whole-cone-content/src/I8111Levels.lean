import I8111Causal

/-! Internal level maps from a jointly definable move rule that commutes with truncation. -/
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


variable {D : Tree M} {r : Prop} {μ : M.obj → M.obj → M.obj}

structure Causal (D T : Tree M) (r : Prop) (μ : M.obj → M.obj → M.obj) : Prop where
  code : ∀ {Γ : Type u} {C : Ctx M Γ} {x y : Γ → M.obj},
    V C x → V C y → V C (fun i => μ (x i) (y i))
  options : ∀ {s h}, Strategy D r s → M.mem h (turns T r M.omega) → OptionAt T h (μ s h)
  restricts : ∀ {s h} {n : N M}, Strategy D r s → M.mem h (turns T r n.v) →
    μ (trim D r s n) h = μ s h

def moves (T : Tree M) (r : Prop) (μ : M.obj → M.obj → M.obj) (X s : M.obj) :=
  draw M (turns T r X) (μ s)

def table (D T : Tree M) (r : Prop) (μ : M.obj → M.obj → M.obj) :=
  rows M (fun n => draw M (stock D r n.v) (moves T r μ n.v))

theorem Causal.move_exact (b : Causal D T r μ) (X s : M.obj) :
    Exact M (turns T r X) (μ s) (moves T r μ X s) :=
  draw_spec _ (b.code (V.const s) (V.root M))

theorem Causal.table_exact (b : Causal D T r μ) :
    Exact M M.omega (read M (table D T r μ)) (table D T r μ) ∧
    ∀ n : N M, read M (table D T r μ) n.v = draw M (stock D r n.v) (moves T r μ n.v) := by
  apply rows_spec (F:=fun n => draw M (stock D r n.v) (moves T r μ n.v))
  let l := (Num.norm (V.root M)).v
  apply drawD (F:=fun z => moves T r μ (asN M z).v) (stockD D r l)
  exact drawD (F:=fun z => μ z.2) (turnsD T r l.up) (b.code (V.last _).up (V.last _))

theorem Causal.row (b : Causal D T r μ) (n : N M) :
    Exact M (stock D r n.v) (moves T r μ n.v) (read M (table D T r μ) n.v) := by
  rw [b.table_exact.2]
  exact draw_spec _ (drawD (F:=μ) (V.const _) (b.code (V.root M).up (V.last _)))

theorem Causal.legal (b : Causal D T r μ) (v : Strategy D r s) :
    Strategy T r (moves T r μ M.omega s) := by
  have d := b.move_exact M.omega s
  refine ⟨d.maps (fun _ e => (b.options v e).1),fun h e => ?_⟩
  rw [d.get e]
  exact (b.options v e).2

theorem Causal.compatible (b : Causal D T r μ) (v : Strategy D r s) (n : N M) :
    moves T r μ n.v (trim D r s n) = trim T r (moves T r μ M.omega s) n := by
  have d := b.move_exact n.v (trim D r s n)
  have a := Legal.trimmed (b.legal v) (down n)
  refine (d.maps (Y:=T.alphabet) ?_).ext a.1 (fun h e => ?_)
  · intro h e
    rw [b.restricts v e]
    exact (b.options v (turns_sub T r (down n) _ e)).1
  rw [d.get e,b.restricts v e,trim_get _ e,(b.move_exact _ _).get (turns_sub T r (down n) _ e)]

theorem Causal.read (b : Causal D T r μ) (v : Strategy D r s) (n : N M) :
    send (table D T r μ) n (trim D r s n) = trim T r (moves T r μ M.omega s) n :=
  ((b.row n).get ((stock_iff _ _ _ _).mpr (Legal.trimmed v (down n)))).trans (b.compatible v n)

theorem Causal.levels (b : Causal D T r μ) (ac : Brief824.Relative.choice M.toSets) :
    Levels D T r (table D T r μ) := by
  obtain ⟨t,d⟩ := strategies_exist D ac r
  refine ⟨b.table_exact.1,fun n => (b.row n).maps ?_,fun n s a m l => ?_⟩
  · intro s e
    obtain ⟨y,v,rfl⟩ := extend_using ((stock_iff _ _ _ _).mp e) d
    rw [b.compatible v,stock_iff]
    exact Legal.trimmed (b.legal v) (down _)
  obtain ⟨y,v,rfl⟩ := extend_using a d
  rw [b.read v,Legal.trim_trim v (down n) l,b.read v,Legal.trim_trim (b.legal v) (down n) l]

theorem Causal.recover (b : Causal D T r μ) (ac : Brief824.Relative.choice M.toSets) (v : Strategy D r s) :
    whole D T r (table D T r μ) s = moves T r μ M.omega s :=
  strategy_ext ((b.levels ac).whole_legal v) (b.legal v)
    (fun n => ((b.levels ac).readback v n).trans (b.read v n))

end IU8111DC.TreeGame.Challenge.Zero
