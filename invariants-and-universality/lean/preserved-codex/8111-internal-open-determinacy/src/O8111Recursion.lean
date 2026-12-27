import O8111Arena

/-! Positive internal recursion on an ordinal segment. Post records only justified cells. A bounded collection of these cells gives the complete table of all earlier stages. -/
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

def Cell (G a : M.obj) (x : N M) := M.mem (M.ordered a x.v) G

def Post (O G : M.obj) := ∀ a x, Cell G a x → Valid x ∧
  (Hit O x ∨ ∃ b, M.mem b a ∧ Force (Cell G b) x)

def Stage (O a : M.obj) (x : N M) := ∃ G, Post O G ∧ Cell G a x

theorem cellD (h : V A a) (g : V A b) (m : Num A i) :
    D A (fun t => Cell (a t) (b t) (i t)) := (g.ord m.v).mem h

theorem forcedD (h : V A a) (g : V A b) (m : Num A i) :
    D A (fun t => Force (Cell (a t) (b t)) (i t)) := by
  let e := m.lo.eq (Num.const 0)
  let r := cellD h.up g.up (advanceD m.up (Num.norm (V.last A)))
  apply D.or
  · apply D.and e; apply D.exN; exact r
  apply D.and e.neg; apply D.allN; exact r

theorem postD (O : M.obj) (g : V A a) : D A (fun t => Post O (a t)) := by
  apply D.all; apply D.allN
  let n := Num.norm (V.last A.up)
  let s := (V.last A).up
  apply D.imp (cellD g.up.up s n)
  apply D.and (validD n)
  apply D.or (hitD O n)
  apply D.ex
  let r := V.last A.up.up
  exact (r.mem s.up).and (forcedD g.up.up.up r n.up)

theorem stageD (O : M.obj) (g : V A a) (m : Num A i) :
    D A (fun t => Stage O (a t) (i t)) := by
  apply D.ex
  let u := V.last A
  exact (postD O u).and (cellD u g.up m.up)

theorem unfold_stage (t : Stage O α x) : Valid x ∧
    (Hit O x ∨ ∃ b, M.mem b α ∧ Force (Stage O b) x) := by
  obtain ⟨G,g,h⟩ := t
  obtain ⟨v,d⟩ := g _ _ h
  refine ⟨v,d.imp_right ?_⟩
  rintro ⟨b,l,e⟩
  exact ⟨b,l,force_mono (P:=Cell G b) (fun _ s => ⟨G,g,s⟩) e⟩

def TableAt (O a G : M.obj) :=
  ∀ z, M.mem z G ↔ ∃ (b : M.obj) (x : N M), M.mem b a ∧ Stage O b x ∧ z = M.ordered b x.v

theorem table_exists (O a : M.obj) : ∃ G, TableAt O a G := by
  let S := M.sUnion (M.pair a M.omega)
  let R := fun z => ∃ (b : M.obj) (x : N M), M.mem b a ∧ Stage O b x ∧ z = M.ordered b x.v
  have d : D (base M) R := by
    apply D.ex; apply D.exN
    let b := (V.last (base M)).up
    let i := Num.norm (V.last (base M).up)
    exact (b.mem (V.const a)).and ((stageD O b i).and ((V.root M).up.up.eq (b.ord i.v)))
  obtain ⟨G,h⟩ := sep (M.power (M.power S)) d
  refine ⟨G,fun z => (h z).trans ⟨And.right,fun v => ⟨?_,v⟩⟩⟩
  obtain ⟨b,x,l,_,rfl⟩ := v
  exact pair_bound ((M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),l⟩)
    ((M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),x.ok⟩)

theorem TableAt.readback (t : TableAt O α G) (b : M.obj) (x : N M) :
    Cell G b x ↔ M.mem b α ∧ Stage O b x := by
  refine (t _).trans ⟨?_,fun ⟨l,s⟩ => ⟨_,_,l,s,rfl⟩⟩
  rintro ⟨c,y,l,s,h⟩
  obtain ⟨rfl,e⟩ := op_inj (M:=M) h
  obtain rfl := N.ext e
  exact ⟨l,s⟩

theorem stage_eq (o : M.Ordinal α) (O : M.obj) (x : N M) :
    Stage O α x ↔ Valid x ∧ (Hit O x ∨ ∃ b, M.mem b α ∧ Force (Stage O b) x) := by
  refine ⟨unfold_stage,?_⟩
  intro h
  obtain ⟨G,g⟩ := table_exists O α
  let R := M.sUnion (M.pair G (M.singleton (M.ordered α x.v)))
  have e (b : M.obj) (y : N M) :
      Cell R b y ↔ (M.mem b α ∧ Stage O b y) ∨ (b = α ∧ y = x) := by
    have a : Cell R b y ↔ Cell G b y ∨ M.ordered b y.v = M.ordered α x.v :=
      (Packed.ambient_zf M).add_iff _ _ _
    rw [a,g.readback]
    exact or_congr Iff.rfl ⟨fun d => ⟨(op_inj (M:=M) d).1,N.ext (op_inj (M:=M) d).2⟩,
      fun ⟨l,m⟩ => by rw [l,m]⟩
  refine ⟨R,?_,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro b y v
  have u : (b = α ∨ M.mem b α) ∧ Valid y ∧
      (Hit O y ∨ ∃ c, M.mem c b ∧ Force (Stage O c) y) := by
    rcases (e _ _).mp v with ⟨l,s⟩|⟨rfl,rfl⟩
    · exact ⟨.inr l,unfold_stage s⟩
    exact ⟨.inl rfl,h⟩
  refine ⟨u.2.1,u.2.2.imp_right ?_⟩
  rintro ⟨c,l,t⟩
  have a : M.mem c α := u.1.elim (fun k => k ▸ l) (fun k => o.1 b k c l)
  exact ⟨c,l,force_mono (P:=Stage O c) (fun j s => (e c j).mpr (.inl ⟨a,s⟩)) t⟩

end Reach

end IU8111DC
