import IU863Run
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Vote
open Masking Prefix
variable {h m T n i j : N M} {P Q : N M → Prop} {L R : M.obj}

def Many (h : N M) (P : N M → Prop) :=
  ∃ f : M.obj, OneOne (val M f) (S h) ∧
    ∀ i, i < S h → val M f i < ev h ∧ P (val M f i)

theorem interval (k : N M) : Card (fun i => i < k) k := by
  apply Lists.card (f:=id) _ (graph_exists (Num.norm (V.root _)))
  exact ⟨fun _ _ _ _ e => e,fun i =>
    ⟨fun v => ⟨_,v,rfl⟩,fun ⟨j,l,e⟩ => (show j = i from e) ▸ l⟩⟩

theorem overlap (v : Many h P) (w : Many h Q) : ∃ j, P j ∧ Q j := by
  obtain ⟨f,r,t⟩ := v
  obtain ⟨g,u,s⟩ := w
  apply Classical.byContradiction
  intro z
  let B := fun a => ∃ i, i < S h ∧ val M f i = a
  let C := fun a => ∃ i, i < S h ∧ val M g i = a
  have p : Card B (S h) := ⟨f,r,fun _ => Iff.rfl⟩
  have q : Card C (S h) := ⟨g,u,fun _ => Iff.rfl⟩
  have m : Card (fun a => B a ∨ C a) (ev (S h)) := by
    apply p.add q _ (fun _ => Iff.rfl)
    rintro _ ⟨i,d,rfl⟩ ⟨j,e,y⟩
    exact z ⟨_,(t i d).2,y ▸ (s j e).2⟩
  have d := m.subset (interval (ev h)) (by
    rintro _ (⟨i,l,rfl⟩|⟨i,l,rfl⟩)
    · exact (t _ l).1
    exact (s _ l).1)
  rw [evS] at d
  exact nlt d (trans (next _) (next _))

theorem Many.map (v : Many h P) (w : ∀ i, i < ev h → P i → Q i) : Many h Q := by
  obtain ⟨f,p,r⟩ := v
  exact ⟨f,p,fun i t => ⟨(r _ t).1,w _ (r _ t).1 (r _ t).2⟩⟩

/-- An internal certificate can witness a candidate output. Nothing
in the certificate need be given to a program as an oracle. -/
def key (r s : Real M) (t u : N M) (c : Real M) (q : N M) :=
  M.ordered (M.ordered r.v s.v) (M.ordered c.v (cp t (cp u q)).v)
def Entry (L : M.obj) (r s : Real M) (t u : N M) (c : Real M) (q : N M) :=
  M.mem (key r s t u c q) L
def Descent (L : M.obj) (T m : N M) (r s : Real M) (t u : N M)
    (c : Real M) (q j : N M) :=
  ∃ v w, ReadsProgram r v (hi (step T m j t r)) ∧
    ReadsProgram s w (hi (step T m j u s)) ∧
      Entry L v w (lo (step T m j t r)) (lo (step T m j u s)) c (S q)
def Coherent (h T m : N M) (L : M.obj) :=
  ∀ r s t u c q, Entry L r s t u c q →
    bx (lo t) (lo u) = bit c q ∧ Many h (Descent L T m r s t u c q)
def Payload (h T m : N M) (r s : Real M) (t u : N M) (c : Real M) :=
  ∃ L, Coherent h T m L ∧ Entry L r s t u c 0

def Compare (M : Model.{u}) (L R : M.obj) (n : N M) :=
  ∀ r s t u c d q p, Entry L r s t u c q → Entry R r s t u d p →
    bit c (plus q n) = bit d (plus p n)

theorem compareD (M : Model.{u}) (L R : M.obj) :
    D (base M) (fun x => Compare M L R (asN M x)) := by
  unfold Compare Entry key
  jl

theorem agree_all (e : Coherent h T m L) (f : Coherent h T m R) (n : N M) :
    Compare M L R n := by
  apply D.ind (r:=Compare M L R) (compareD _ _ _) _ _ n
  · intro r s t u c d q p a b
    rw [p0,p0,← (e _ _ _ _ _ _ a).1,← (f _ _ _ _ _ _ b).1]
  intro i ih r s t u c d q p a b
  obtain ⟨j,⟨x,y,l,v,g⟩,⟨x',y',k,w,z⟩⟩ :=
    overlap (e _ _ _ _ _ _ a).2 (f _ _ _ _ _ _ b).2
  obtain rfl := l.unique k
  obtain rfl := v.unique w
  rw [ps,ps,← sp,← sp]
  exact ih _ _ _ _ _ _ _ _ g z

theorem unique {r s c d : Real M} (p : Payload h T m r s i j c)
    (q : Payload h T m r s i j d) : c = d := by
  obtain ⟨L,e,a⟩ := p
  obtain ⟨R,f,b⟩ := q
  apply Real.by_bit; intro n
  simpa only [zp] using agree_all e f n _ _ _ _ _ _ _ _ a b
end Vote

end IU863.Labels
end
