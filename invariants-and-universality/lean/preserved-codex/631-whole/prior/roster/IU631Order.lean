import IU631Category
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

def Linear (M : Model.{u}) (κ : M.obj) :=
  ∀ x y, M.mem x κ → M.mem y κ → M.mem x y ∨ x = y ∨ M.mem y x

theorem minMem {s : M.obj} {P : M.obj → Prop} (dp : D (base M) P)
    (bound : ∀ x, P x → M.mem x s) (ex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, M.mem y x → ¬ P y := by
  obtain ⟨t,ht⟩ := sep s dp
  have e (x) : M.mem x t ↔ P x := (ht _).trans ⟨And.right,fun h => ⟨bound _ h,h⟩⟩
  have ne : t ≠ M.empty := by
    obtain ⟨x,hx⟩ := ex
    intro k
    exact M.empty_spec _ (k ▸ (e x).mpr hx)
  obtain ⟨x,hx,k⟩ := M.foundation t ne
  exact ⟨x,(e x).mp hx,fun y hy p => k y hy ((e y).mpr p)⟩

def ix (M : Model.{u}) (p a b c : M.obj) := M.ordered p (M.ordered a (M.ordered b c))
def IX (M : Model.{u}) (κ : M.obj) := bound M M.omega (bound M κ (bound M κ κ))
def Query (M : Model.{u}) (κ I x p a b c : M.obj) :=
  M.mem p M.omega ∧ M.mem a κ ∧ M.mem b κ ∧ M.mem c κ ∧
  M.mem (M.ordered x (ix M p a b c)) I
def First (M : Model.{u}) (κ I x p a b c : M.obj) :=
  Query M κ I x p a b c ∧
  (∀ q, M.mem q p → ¬ ∃ d e f, Query M κ I x q d e f) ∧
  (∀ d, M.mem d a → ¬ ∃ e f, Query M κ I x p d e f) ∧
  (∀ e, M.mem e b → ¬ ∃ f, Query M κ I x p a e f) ∧
  (∀ f, M.mem f c → ¬ Query M κ I x p a b f)

def Readout (M : Model.{u}) (κ I x y : M.obj) :=
  (y = M.empty ∧ ¬ ∃ p a b c, Query M κ I x p a b c) ∨
  ∃ p a b c, First M κ I x p a b c ∧ y = ix M p a b c

theorem queryD {κ I X : M.obj} (ha : V A a) (hb : V A b) (hc : V A c) (hd : V A d) :
    D A (fun t => Query M κ I X (a t) (b t) (c t) (d t)) := by
  unfold Query ix
  fo

theorem firstExists {κ I X : M.obj}
    (h : ∃ p a b c, Query M κ I X p a b c) :
    ∃ p a b c, First M κ I X p a b c := by
  let P := Query M κ I X
  have m : D (base M) (fun p => ∃ a b c, P p a b c) := by
    unfold P
    repeat' first | with_reducible apply queryD | fo1
  obtain ⟨p,t,ep⟩ := minMem (s:=M.omega) m
    (by rintro _ ⟨_,_,_,u⟩; exact u.1) h
  have n : D (base M) (fun a => ∃ b c, P p a b c) := by
    unfold P
    repeat' first | with_reducible apply queryD | fo1
  obtain ⟨a,u,ea⟩ := minMem (s:=κ) n
    (by rintro _ ⟨_,_,v⟩; exact v.2.1) t
  have r : D (base M) (fun b => ∃ c, P p a b c) := by
    unfold P
    repeat' first | with_reducible apply queryD | fo1
  obtain ⟨b,v,eb⟩ := minMem (s:=κ) r
    (by rintro _ ⟨_,w⟩; exact w.2.2.1) u
  obtain ⟨c,w,ec⟩ := minMem (s:=κ) (P:=P p a b)
    (queryD (V.const _) (V.const _) (V.const _) (V.root M))
    (fun _ z => z.2.2.2.1) v
  exact ⟨p,a,b,c,w,ep,ea,eb,ec⟩

theorem omegaLin (M : Model.{u}) : Linear M M.omega := by
  intro x y hx hy
  rcases total (⟨x,hx⟩ : N M) ⟨y,hy⟩ with (k|k)|k
  · exact .inr (.inl (congrArg N.v k))
  · exact .inl k
  · exact .inr (.inr k)

theorem firstUnique {κ I X p a b c q d e f : M.obj}
    (lin : Linear M κ) (l : First M κ I X p a b c) (r : First M κ I X q d e f) :
    p = q ∧ a = d ∧ b = e ∧ c = f := by
  have qeq : p = q := by
    rcases omegaLin M p q l.1.1 r.1.1 with h|h|h
    · exact (r.2.1 p h ⟨a,b,c,l.1⟩).elim
    · exact h
    · exact (l.2.1 q h ⟨d,e,f,r.1⟩).elim
  subst q
  have deq : a = d := by
    rcases lin a d l.1.2.1 r.1.2.1 with h|h|h
    · exact (r.2.2.1 a h ⟨b,c,l.1⟩).elim
    · exact h
    · exact (l.2.2.1 d h ⟨e,f,r.1⟩).elim
  subst d
  have eeq : b = e := by
    rcases lin b e l.1.2.2.1 r.1.2.2.1 with h|h|h
    · exact (r.2.2.2.1 b h ⟨c,l.1⟩).elim
    · exact h
    · exact (l.2.2.2.1 e h ⟨f,r.1⟩).elim
  subst e
  rcases lin c f l.1.2.2.2.1 r.1.2.2.2.1 with h|h|h
  · exact (r.2.2.2.2 c h l.1).elim
  · exact ⟨rfl,rfl,rfl,h⟩
  · exact (l.2.2.2.2 f h r.1).elim

theorem functionalRead {κ : M.obj} (lin : Linear M κ) (I x : M.obj) :
    ∃ y, Readout M κ I x y ∧ ∀ z, Readout M κ I x z → z = y := by
  by_cases h : ∃ p a b c, Query M κ I x p a b c
  · obtain ⟨p,a,b,c,l⟩ := firstExists h
    refine ⟨_,.inr ⟨p,a,b,c,l,rfl⟩,?_⟩
    rintro _ (⟨_,n⟩|⟨q,d,e,f,r,rfl⟩)
    · exact (n h).elim
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := firstUnique lin l r
      rfl
  · refine ⟨_,.inl ⟨rfl,h⟩,?_⟩
    rintro _ (⟨e,_⟩|⟨p,a,b,c,r,_⟩)
    · exact e
    · exact (h ⟨p,a,b,c,r.1⟩).elim

end IU631FO
