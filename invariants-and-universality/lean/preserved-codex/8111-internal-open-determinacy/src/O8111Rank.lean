import O8111Stages

/-! Least ordinal entry times are defined by Separation and Foundation. Replacement collects the actual rank graph. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b c : Γ → M.obj}
variable {O U G X α β : M.obj} {x y n d : N M} {p q : Plays M}

namespace Reach

theorem subD (u : V A a) (v : V A b) : D A (fun t => M.sub (a t) (b t)) := by
  apply D.all
  exact ((V.last A).mem u.up).imp ((V.last A).mem v.up)

theorem transitiveD (u : V A a) : D A (fun t => M.isTrans (a t)) := by
  apply D.all
  exact ((V.last A).mem u.up).imp (subD (V.last A) u.up)

theorem ordinalD (u : V A a) : D A (fun t => M.Ordinal (a t)) := by
  apply D.and (transitiveD u)
  apply D.and
  · apply D.all
    exact ((V.last A).mem u.up).imp (transitiveD (V.last A))
  apply D.all; apply D.all
  let x := (V.last A).up
  let y := V.last A.up
  exact (x.mem u.up.up).imp ((y.mem u.up.up).imp ((x.eq y).or ((x.mem y).or (y.mem x))))

def Won (O : M.obj) (x : N M) := ∃ a, M.Ordinal a ∧ Stage O a x
def Earliest (O : M.obj) (x : N M) (a : M.obj) :=
  M.Ordinal a ∧ Stage O a x ∧ ∀ b, M.mem b a → ¬ Stage O b x
def rank (O : M.obj) (x : N M) := pick M.empty (Earliest O x)

theorem wonD (O : M.obj) (m : Num A i) : D A (fun t => Won O (i t)) := by
  apply D.ex
  exact (ordinalD (V.last A)).and (stageD O (V.last A) m.up)

theorem earliestD (O : M.obj) (m : Num A i) (v : V A a) :
    D A (fun t => Earliest O (i t) (a t)) := by
  apply D.and (ordinalD v)
  apply D.and (stageD O v m)
  apply D.all
  exact ((V.last A).mem v.up).imp (stageD O (V.last A) m.up).neg

theorem rankD (O : M.obj) (m : Num A i) : V A (fun t => rank O (i t)) :=
  V.pick (r:=fun t => Earliest O (i t)) (V.const _) (earliestD O m.up (V.last A))

theorem cmp (o : M.Ordinal α) (p : M.Ordinal β) :
    α = β ∨ M.mem α β ∨ M.mem β α :=
  (Packed.ambient_zf M).compare (a:=α) (b:=β) o p

theorem rank_spec (h : Won O x) : Earliest O x (rank O x) := by
  obtain ⟨a,o,t⟩ := h
  obtain ⟨S,s⟩ := sep (M.succ a) (stageD O (V.root M) (Num.const x))
  have l := (s a).mpr ⟨(succ_mem a a).mpr (.inl rfl),t⟩
  obtain ⟨b,u,k⟩ := M.foundation S (fun e => M.empty_spec a (e ▸ l))
  obtain ⟨j,d⟩ := (s b).mp u
  have r := succ_ord o
  have f : Earliest O x b :=
    ⟨below r j,d,fun c m v => k _ m ((s c).mpr ⟨r.1 _ j _ m,v⟩)⟩
  have unique (c) (g : Earliest O x c) : c = b := by
    rcases cmp g.1 f.1 with e|e|e
    · exact e
    · exact (f.2.2 _ e g.2.1).elim
    exact (g.2.2 _ e d).elim
  rw [rank,pick_spec f unique]
  exact f

theorem outside_rank (h : ¬ Won O x) : rank O x = M.empty :=
  (pick_iff M.empty (Earliest O x) M.empty).mpr
    (.inr ⟨rfl,fun ⟨a,k,_⟩ => h ⟨a,k.1,k.2.1⟩⟩) |>.symm

theorem rank_ordinal (O : M.obj) (x : N M) : M.Ordinal (rank O x) := by
  by_cases h : Won O x
  · exact (rank_spec h).1
  rw [outside_rank h]
  exact zero_ord _

theorem rank_below (o : M.Ordinal α) (l : M.mem β α) (t : Stage O β x) :
    M.mem (rank O x) α := by
  have u := below o l
  have r := rank_spec (O:=O) (x:=x) ⟨β,u,t⟩
  rcases cmp r.1 u with e|e|e
  · rwa [e]
  · exact o.1 _ l _ e
  exact (r.2.2 β e t).elim

theorem rank_graph (O : M.obj) :
    ∃ G, ExactSeq M G ∧ ∀ x : N M, read M G x.v = rank O x :=
  exact_seq (f:=rank O) (rankD O (Num.norm (V.root M)))

end Reach

end IU8111DC
