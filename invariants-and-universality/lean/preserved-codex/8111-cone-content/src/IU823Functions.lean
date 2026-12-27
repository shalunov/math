import IU823Pair
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

abbrev Fn (M : Model.{u}) := N M → N M
variable {t u : Γ → Fn M}

theorem Graph.fun_eq {f : Fn M} {s : M.obj} (h : Graph f s) : val M s = f :=
  funext h.val_eq

theorem exTable (W : M.obj) (P : Fn M → Prop) :
    (∃ f : Fn M, Table W f ∧ P f) ↔
    ∃ s, M.mem s W ∧ Graph (val M s) s ∧ P (val M s) := by
  constructor
  · rintro ⟨f,⟨s,h,g⟩,p⟩
    exact ⟨s,h,by rwa [g.fun_eq],by rwa [g.fun_eq]⟩
  · rintro ⟨s,h,g,p⟩; exact ⟨_,⟨s,h,g⟩,p⟩
theorem allInside (P : Fn M → Prop) :
    (∀ f : Fn M, Inside f → P f) ↔ ∀ s, Graph (val M s) s → P (val M s) := by
  constructor
  · exact fun h s g => h _ ⟨s,g⟩
  · rintro h f ⟨s,g⟩
    exact g.fun_eq ▸ h s (by rw [g.fun_eq]; exact g)

def FnV (A : Ctx M Γ) (t : Γ → Fn M) :=
  Num A.up (fun x => t x.1 (asN M x.2))

theorem FnV.up (d : FnV A t) : FnV A.up (fun x => t x.1) := by
  unfold FnV Num at d ⊢
  apply V.pull (B:=A.up.up) (r:=fun x => (x.1.1,x.2)) d
  intro f h
  rcases h with rfl|⟨v,hv,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨v,hv,rfl⟩,rfl⟩

theorem FnV.call (d : FnV A t) (h : Num A i) :
    Num A (fun a => t a (i a)) := by
  unfold FnV Num V at d
  unfold Num V
  have b : D A.up.up (fun x => x.1.2 = (t x.1.1 (asN M x.2)).v) := by
    apply D.pull (B:=A.up.up) (r:=fun x => ((x.1.1,x.2),x.1.2)) d
    intro f h
    rcases h with rfl|⟨v,hv,rfl⟩
    · exact .inr ⟨_,.inl rfl,rfl⟩
    rcases hv with rfl|⟨w,hw,rfl⟩
    · exact .inl rfl
    exact .inr ⟨_,.inr ⟨_,hw,rfl⟩,rfl⟩
  refine (D.ex (r:=fun a : Γ × M.obj => fun y => y = (i a.1).v ∧
    a.2 = (t a.1 (asN M y)).v) (D.and h.up b)).congr ?_
  intro a
  simp only [exists_eq_left,asN_v]

theorem FnV.fixed {t : Fn M} (h : Inside t) : FnV A (fun _ => t) := by
  obtain ⟨s,g⟩ := h
  rw [← g.fun_eq]; unfold FnV; fd

theorem FnV.internal (d : FnV A t) (a : Γ) : Inside (t a) := by
  apply graph_exists
  unfold FnV Num at d
  unfold Num
  apply V.pull (B:=base M) (r:=fun x => (a,x)) d
  intro f h
  rcases h with rfl|⟨w,_,rfl⟩
  · exact .inl rfl
  · exact (base M).param (w a)

theorem D.graph {s : Γ → M.obj} (d : FnV A t) (h : V A s) :
    D A (fun a => Graph (t a) (s a)) := by
  unfold Graph
  apply D.all; apply D.iff; · fd
  apply D.exN; apply V.eq; · fd
  apply V.ord; · fd
  apply Num.v
  exact d.up.up.call (by fd)

theorem D.inside (d : FnV A t) : D A (fun a => Inside (t a)) :=
  D.ex (r:=fun a s => Graph (t a) s) (D.graph d.up (V.last _))

theorem D.table {s : Γ → M.obj} (w : V A s) (d : FnV A t) :
    D A (fun a => Table (s a) (t a)) :=
  D.ex (r:=fun a z => M.mem z (s a) ∧ Graph (t a) z)
    (((V.last _).mem w.up).and (D.graph d.up (V.last _)))

theorem D.exTable {w : Γ → M.obj} {r : Γ → Fn M → Prop}
    (d : D A.up (fun a => M.mem a.2 (w a.1) ∧ Graph (val M a.2) a.2 ∧ r a.1 (val M a.2))) :
    D A (fun a => ∃ f : Fn M, Table (w a) f ∧ r a f) :=
  (D.ex (r:=fun a z => M.mem z (w a) ∧ Graph (val M z) z ∧ r a (val M z)) d).congr
    fun _ => (IU823FO.exTable _ _).symm

theorem D.fnEq {s : Γ → Fn M}
    (d : D A.up (fun a => t a.1 (asN M a.2) = s a.1 (asN M a.2))) :
    D A (fun a => t a = s a) :=
  (D.allN (r:=fun a i => t a i = s a i) d).congr fun _ => funext_iff.symm

theorem FnV.rd (h : V A f) : FnV A (fun a => val M (f a)) := by
  unfold FnV; fd

syntax "fo3" : tactic
macro_rules
  | `(tactic| fo3) => `(tactic| first
    | with_reducible apply D.graph | with_reducible apply FnV.rd
    | with_reducible apply D.table | with_reducible apply D.exTable
    | with_reducible apply D.fnEq | fo2)
macro "fg" : tactic => `(tactic| repeat' fo3)


def graphOf (t : Fn M) := pick M.empty (Graph t)
theorem Inside.graph {t : Fn M} (h : Inside t) : Graph t (graphOf t) := by
  obtain ⟨s,g⟩ := h
  rw [graphOf,pick_spec g (fun z e => e.eq g)]
  exact g
theorem FnV.graph (d : FnV A t) : V A (fun a => graphOf (t a)) :=
  V.pick (r:=fun a s => Graph (t a) s) (V.const _) (D.graph d.up (V.last _))
theorem FnV.rep (d : FnV A t) : t = fun a => val M (graphOf (t a)) :=
  funext fun a => (d.internal a).graph.fun_eq.symm

theorem rearrange2 (w : M.obj) (r : Fn M → Fn M → Prop) :
    (∃ a b, Table w a ∧ Table w b ∧ r a b) ↔ (∃ a, Table w a ∧ ∃ b, Table w b ∧ r a b) :=
  ⟨fun ⟨a,b,h,k,e⟩ => ⟨a,h,b,k,e⟩,fun ⟨a,h,b,k,e⟩ => ⟨a,b,h,k,e⟩⟩
theorem rearrange3 (w : M.obj) (r : Fn M → Fn M → Fn M → Prop) :
    (∃ a b c, Table w a ∧ Table w b ∧ Table w c ∧ r a b c) ↔
    (∃ a, Table w a ∧ ∃ b, Table w b ∧ ∃ c, Table w c ∧ r a b c) :=
  ⟨fun ⟨a,b,c,h,k,l,e⟩ => ⟨a,h,b,k,c,l,e⟩,fun ⟨a,h,b,k,c,l,e⟩ => ⟨a,b,c,h,k,l,e⟩⟩

set_option maxHeartbeats 2000000
theorem D.insnV {w : Γ → M.obj} (o : V A f) (y : V A g) (v : V A w) :
    D A (fun a => Instruction (val M (f a)) (w a) (val M (g a))) := by
  simp only [Instruction,rearrange3 (M:=M),rearrange2 (M:=M)]
  repeat' first | fo3 | with_reducible apply Num.iter
  change Num A.up (fun a => asN M a.2); fd

theorem D.insn {w : Γ → M.obj} (o : FnV A u) (y : FnV A t) (v : V A w) :
    D A (fun a => Instruction (u a) (w a) (t a)) := by
  rw [o.rep,y.rep]
  exact D.insnV o.graph y.graph v

theorem D.closed (o : FnV A t) (w : V A f) :
    D A (fun a => Closed (t a) (f a)) := by
  unfold Closed
  simp only [allInside]
  apply D.all
  apply D.imp; · fg
  apply D.imp (D.insn o.up (FnV.rd (V.last _)) w.up)
  fg

theorem D.comp (o : FnV A u) (y : FnV A t) :
    D A (fun a => Computes (u a) (t a)) := by
  unfold Computes
  apply D.and (D.inside y)
  apply D.all
  exact (D.closed o.up (V.last _)).imp (D.table (V.last _) y.up)

end IU823FO
