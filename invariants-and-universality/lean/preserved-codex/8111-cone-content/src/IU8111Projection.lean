import IU8111Internal

/-! Geometry of the remaining DC payoff. The arguments here use ZF
alone. The board and all the points and section injections are internal. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


variable {p q s : Fn M} {k a : N M} {F : M.obj}

/-- Countability by an injection into the model's omega. No choice
of a simultaneous enumeration of sections. -/
def AtMostCountable (M : Model.{u}) (P : Real M → Prop) :=
  ∃ g : M.obj, ∀ x y : Real M, P x → P y →
    asN M (read M g x.v) = asN M (read M g y.v) → x = y

def Sections (M : Model.{u}) (F : M.obj) :=
  ∀ x, AtMostCountable M (Member M F x)

def Avoids (M : Model.{u}) (F : M.obj) (p q : Fn M) (r : Real M) :=
  Member M F (outcome p q) r ∧ ¬ Trapped p r

theorem thin (h : Sections M F) (p q : Fn M) :
    AtMostCountable M (Avoids M F p q) := by
  obtain ⟨g,e⟩ := h (outcome p q)
  exact ⟨g,fun x y a b => e x y a.1 b.1⟩

theorem responseIn (h : Inside p) : Inside (responseBits p) :=
  graph_exists ((FnV.fixed h).call (Num.norm (V.root M)).s).lo

theorem continuous_outcome (h : Inside p) (g : Inside q) (n : N M)
    {p' q' : Fn M} (h' : Inside p') (g' : Inside q')
    (u : Prefix p p' (S n)) (v : Prefix q q' (S n)) :
    Agree (outcome p q) (outcome p' q') n := by
  intro j l
  rcases parity j with ⟨i,rfl|rfl⟩
  · have t : i < n := llt (leP _ _) l
    rw [ev,outcome,outcome,(join_spec _ _ i).1,(join_spec _ _ i).1,g.bit_tape,g'.bit_tape,
      v i (trans t (next _))]
  have t : i < n := llt (ll (leP _ _) (le_of_lt (next _))) l
  rw [ev,outcome,outcome,(join_spec _ _ i).2,(join_spec _ _ i).2,
    (responseIn h).bit_tape,(responseIn h').bit_tape,responseBits,responseBits,u _ (ss.mpr t)]

theorem open_trapped {r : Real M} (h : Trapped p r) :
    ∃ n, ∀ p' r', Prefix p p' n → Agree r r' n → Trapped p' r' := by
  rcases h with ⟨w,l,c⟩ | ⟨i,w,l,c⟩
  · refine ⟨S (lo w),fun t y a b => .inl ⟨w,?_,c.transfer (b.mono (.inr (next _)))⟩⟩
    rw [← a 0 (ltS.mpr (zle _))]
    exact l
  let m := plus (S i) (lo w)
  refine ⟨S m,fun t y a b => .inr ⟨i,w,?_,c.transfer
    (b.mono (ll (leQ _ _) (.inr (next _))))⟩⟩
  rw [later,← a (S i) (ltS.mpr (leP _ _))]
  exact l

theorem closed_legal (h : ¬ LegalPlay k a p) :
    ∃ n, ∀ p', Prefix p p' n → ¬ LegalPlay k a p' := by
  by_cases c : Cap (finiteOpen (p 0)) k a
  · obtain ⟨i,d⟩ := Classical.not_forall.mp
      (show ¬ ∀ i, Legal (later p i) (rate k i) from fun w => h ⟨c,w⟩)
    refine ⟨S (S i),fun t u v => d ?_⟩
    rw [later,u _ (next _)]
    exact v.2 i
  exact ⟨1,fun t u v => c (by rw [u 0 (next _)]; exact v.1)⟩

def Board (M : Model.{u}) (F : M.obj) (k a : N M) (W : M.obj) :=
  (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
    ∀ p q : Fn M, Inside p → Inside q →
      ((∃ z, pairPlay p q z ∧ M.mem z W) ↔
        LegalPlay k a p ∧ ¬∃ r, Avoids M F p q r)

theorem board_exists (M : Model.{u}) (F : M.obj) (k a : N M) :
    ∃ W, Board M F k a W := by
  have d : PayDef M (Stops M F k a) :=
    fun u v => stopsD F (Num.const k) (Num.const a) (FnV.rd u) (FnV.rd v)
  obtain ⟨W,h,e⟩ := payoff d
  refine ⟨W,h,fun p q u v => (e p q u v).trans ?_⟩
  exact and_congr_right fun _ =>
    ⟨fun c ⟨r,m,t⟩ => t (c r m),fun z r m => not_not.mp fun t => z ⟨r,m,t⟩⟩

theorem board_decided {W : M.obj} (w : Board M F k a W)
    (h : Wins M W True ∨ Wins M W False) : Decided M F k a := by
  have t (p q) (u : Inside p) (v : Inside q) :
      (∃ z, pairPlay (M:=M) p q z ∧ M.mem z W) ↔ Stops M F k a p q :=
    (w.2 _ _ u v).trans (and_congr_right fun _ =>
      ⟨fun z r m => not_not.mp fun f => z ⟨r,m,f⟩,fun c ⟨r,m,f⟩ => f (c r m)⟩)
  rcases h with ⟨s,c,g⟩|⟨s,c,g⟩
  · exact .inl ⟨s,c,fun p q u v a => (t _ _ u v).mp
      ((g p q u v (by simpa only [ite_true,PlaysI] using a)).mpr trivial)⟩
  refine .inr ⟨s,c,fun l j a v => ?_⟩
  exact (g _ _ (fnVal M l) (fnVal M j) (by simpa only [ite_false,PlaysII] using a)).mp
    ((t _ _ (fnVal M l) (fnVal M j)).mpr v)

end IU8111
