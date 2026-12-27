import H8111Shell

/-! Supported membership in an internal ordinal-indexed table of legal histories. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Reachability
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {r : Prop} {H R X Y G Q F f g h p s x y z α β : M.obj} {n m k : N M}


def child (T : Tree M) (f x : M.obj) := snoc f (depth T f) x

theorem childD (T : Tree M) (v : V C a) (w : V C b) :
    V C (fun t => child T (a t) (b t)) := snocD v (depthD T v) w

def Force (T : Tree M) (r : Prop) (P : M.obj → Prop) (f : M.obj) :=
  (Turn r (depth T f) ∧ ∃ x, OptionAt T f x ∧ P (child T f x)) ∨
  (¬Turn r (depth T f) ∧ ∀ x, OptionAt T f x → P (child T f x))

theorem force_mono {P W : M.obj → Prop} (l : ∀ g, P g → W g)
    (a : Force T r P f) : Force T r W f := by
  rcases a with ⟨w,x,h,t⟩|⟨w,t⟩
  · exact .inl ⟨w,x,h,l _ t⟩
  exact .inr ⟨w,fun x h => l _ (t x h)⟩

def Cell (M : Model.{u}) (G a f : M.obj) := M.mem (M.ordered a f) G

def Post (T : Tree M) (H : M.obj) (r : Prop) (G : M.obj) :=
  ∀ a f, Cell M G a f → M.mem f T.nodes ∧
    (M.mem f H ∨ ∃ b, M.mem b a ∧ Force T r (Cell M G b) f)

def Stage (T : Tree M) (H : M.obj) (r : Prop) (a f : M.obj) :=
  ∃ G, Post T H r G ∧ Cell M G a f

theorem cellD (u : V C a) (v : V C b) (w : V C c) :
    D C (fun t => Cell M (a t) (b t) (c t)) := (v.ord w).mem u

theorem forcedD (T : Tree M) (r : Prop) (u : V C a) (v : V C b) (w : V C c) :
    D C (fun t => Force T r (Cell M (a t) (b t)) (c t)) := by
  let l := turnD r (depthD T w)
  let k := optionD T w.up (V.last C)
  let e := cellD u.up v.up (childD T w.up (V.last C))
  apply D.or
  · apply D.and l; apply D.ex; exact k.and e
  apply D.and l.neg; apply D.all; exact k.imp e

theorem postD (T : Tree M) (H : M.obj) (r : Prop) (u : V C a) :
    D C (fun t => Post T H r (a t)) := by
  apply D.all; apply D.all
  let z := V.last C.up
  let e := (V.last C).up
  apply D.imp (cellD u.up.up e z)
  apply D.and (z.mem (V.const _))
  apply D.or (z.mem (V.const _))
  apply D.ex
  let w := V.last C.up.up
  exact (w.mem e.up).and (forcedD T r u.up.up.up w z.up)

theorem stageD (T : Tree M) (H : M.obj) (r : Prop) (v : V C a) (w : V C b) :
    D C (fun t => Stage T H r (a t) (b t)) := by
  apply D.ex
  exact (postD T H r (V.last C)).and (cellD (V.last C) v.up w.up)

theorem unfold_stage (t : Stage T H r α f) : M.mem f T.nodes ∧
    (M.mem f H ∨ ∃ b, M.mem b α ∧ Force T r (Stage T H r b) f) := by
  obtain ⟨G,g,h⟩ := t
  obtain ⟨v,d⟩ := g _ _ h
  refine ⟨v,d.imp_right ?_⟩
  rintro ⟨b,l,e⟩
  exact ⟨b,l,force_mono (P:=Cell M G b) (fun _ s => ⟨G,g,s⟩) e⟩

def TableAt (T : Tree M) (H : M.obj) (r : Prop) (a G : M.obj) :=
  ∀ z, M.mem z G ↔ ∃ b f, M.mem b a ∧ Stage T H r b f ∧ z = M.ordered b f

theorem table_exists (T : Tree M) (H : M.obj) (r : Prop) (α : M.obj) :
    ∃ G, TableAt T H r α G := by
  let R := fun z => ∃ b f, M.mem b α ∧ Stage T H r b f ∧ z = M.ordered b f
  have d : D (base M) R := by
    apply D.ex; apply D.ex
    let u := (V.last (base M)).up
    let v := V.last (base M).up
    exact (u.mem (V.const α)).and ((stageD T H r u v).and ((V.root M).up.up.eq (u.ord v)))
  obtain ⟨G,h⟩ := sep (productBox M α T.nodes) d
  refine ⟨G,fun z => (h z).trans ⟨And.right,fun v => ⟨?_,v⟩⟩⟩
  obtain ⟨b,x,l,s,rfl⟩ := v
  exact product_mem l (unfold_stage s).1

theorem TableAt.readback (t : TableAt T H r α G) (b f : M.obj) :
    Cell M G b f ↔ M.mem b α ∧ Stage T H r b f := by
  refine (t _).trans ⟨?_,fun ⟨l,s⟩ => ⟨_,_,l,s,rfl⟩⟩
  rintro ⟨c,y,l,s,h⟩
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) h
  exact ⟨l,s⟩

theorem stage_eq (o : M.Ordinal α) (T : Tree M) (H : M.obj) (r : Prop) (x : M.obj) :
    Stage T H r α x ↔ M.mem x T.nodes ∧
      (M.mem x H ∨ ∃ b, M.mem b α ∧ Force T r (Stage T H r b) x) := by
  refine ⟨unfold_stage,?_⟩
  intro h
  obtain ⟨G,g⟩ := table_exists T H r α
  let R := M.sUnion (M.pair G (M.singleton (M.ordered α x)))
  have e (b y : M.obj) :
      Cell M R b y ↔ (M.mem b α ∧ Stage T H r b y) ∨ (b = α ∧ y = x) := by
    have a : Cell M R b y ↔ Cell M G b y ∨ M.ordered b y = M.ordered α x :=
      (Packed.ambient_zf M).add_iff _ _ _
    rw [a,g.readback]
    exact or_congr Iff.rfl ⟨fun d => op_inj (M:=M) d,fun ⟨l,m⟩ => by rw [l,m]⟩
  refine ⟨R,?_,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro b y v
  have u : (b = α ∨ M.mem b α) ∧ M.mem y T.nodes ∧
      (M.mem y H ∨ ∃ c, M.mem c b ∧ Force T r (Stage T H r c) y) := by
    rcases (e _ _).mp v with ⟨l,s⟩|⟨rfl,rfl⟩
    · exact ⟨.inr l,unfold_stage s⟩
    exact ⟨.inl rfl,h⟩
  refine ⟨u.2.1,u.2.2.imp_right ?_⟩
  rintro ⟨c,l,t⟩
  have a : M.mem c α := u.1.elim (fun k => k ▸ l) (fun k => o.1 b k c l)
  exact ⟨c,l,force_mono (P:=Stage T H r c) (fun j s => (e c j).mpr (.inl ⟨a,s⟩)) t⟩

end IU8111DC.TreeGame.Reachability
