import IU863MachineChain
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

namespace Search
open Prefix Vote
variable {P Q : N M → Prop} {p b n q i j T m h : N M} {r s : Real M} {o a d : Fn M}

def Poll (h w : N M) (P : N M → Prop) :=
  ∀ i, i < S h → look w i < ev h ∧
    (∀ j, j < S h → i = j ∨ look w i ≠ look w j) ∧ P (look w i)

theorem poll_iff : (∃ w, Poll h w P) ↔ Many h P := by
  constructor
  · rintro ⟨w,d⟩
    obtain ⟨f,t⟩ := (graph_exists (t:=look w) (by fw)).repr
    refine ⟨f,?_⟩
    rw [← t]
    exact ⟨fun i j u v e => ((d i u).2.1 j v).resolve_right (fun z => z e),
      fun i u => ⟨(d i u).1,(d i u).2.2⟩⟩
  rintro ⟨f,g,v⟩
  refine ⟨tab (S h) (val M f),fun i u => ?_⟩
  rw [look_tab (fnVal _ _) u]
  refine ⟨(v _ u).1,fun j t => ?_,(v _ u).2⟩
  rw [look_tab (fnVal _ _) t]
  exact or_iff_not_imp_left.mpr (fun e d => e (g _ _ u t d))

def Canon (n w : N M) := tab n (look w)
theorem canon_eq (r : Real M) (m w : N M) (d : ∀ i, i < m → bit r i = look w i) :
    Canon m w = Cyl r m := by
  apply D.ind (r:=fun t => (∀ i, i < t → bit r i = look w i) → Canon t w = Cyl r t) _ _ _ m d
  · apply D.imp; · jl
    apply Num.eq _ (cylD (RV.const _) (Num.norm (V.root _)))
    unfold Canon
    exact (Num.norm (V.root M)).tab (FnV.fixed (graph_exists (by fw)))
  · intro _
    have s (a : Fn M) (u : Inside a) : stack a 0 = 0 :=
      iter_zero 0 (s:=fun i t => cp (a i) t) (fun i t => ((FnV.fixed u).call i).cp t)
    rw [Canon,Cyl,tab,tab,s _ (graph_exists (by fw)),s _ (bitIn _)]
  intro i ih e
  have g := congrArg hi (ih (fun _ v => e _ (trans v (next _))))
  simp only [Canon,Cyl,tab,hi_cp] at g
  rw [Canon,Cyl,tab,tab,stack_s (graph_exists (by fw)),stack_s (bitIn _),g,e i (next _)]

theorem canon_comp (u : Computes o a) (v : Computes o d) :
    Computes o (fun i => Canon (a i) (d i)) :=
  u.tab (r:=fun i => look (d i)) ((v.ap Computes.ident.left).look Computes.ident.right)

def tally (p q i j n b : N M) :=
  cp 1 (cp p (cp q (cp i (cp j (cp n b)))))
def Say (P : N M → Prop) (p q i j n b : N M) := P (tally p q i j n b)
def Next (P : N M → Prop) (p q l v n b : N M) :=
  Say P (sub p (hi l)) (sub q (hi v)) (lo l) (lo v) n b
def send (T m i w a : N M) := look (look T (cp i (Canon m w))) a
def Ballot (h T m : N M) (P : N M → Prop) (p q i j n b w : N M) :=
  (n = 0 ∧ bx (lo i) (lo j) = b) ∨
    (n ≠ 0 ∧ (∀ t, t < m → Read P p t (look (lo w) t)) ∧
      (∀ t, t < m → Read P q t (look (lo (hi w)) t)) ∧
        Poll h (hi (hi w)) (fun a => Next P p q
          (send T m i (lo w) a) (send T m j (lo (hi w)) a) (pred n) b))

theorem ballot_zero : (∃ w, Ballot h T m P p q i j 0 b w) ↔ bx (lo i) (lo j) = b := by
  exact ⟨fun ⟨_,t⟩ => (t.resolve_right (fun z => z.1 rfl)).2,
    fun t => ⟨0,.inl ⟨rfl,t⟩⟩⟩

theorem ballot_succ (x : Exact P p (bit r)) (y : Exact P q (bit s)) :
    (∃ w, Ballot h T m P p q i j (S n) b w) ↔
      Many h (fun a => Next P p q (step T m a i r) (step T m a j s) n b) := by
  rw [← poll_iff]
  constructor
  · rintro ⟨w,e⟩
    obtain ⟨_,d,f,g⟩ := e.resolve_left (fun u => sn _ u.1)
    have a := canon_eq r m (lo w) (fun t l => (x _ _).mp (d t l))
    have v := canon_eq s m (lo (hi w)) (fun t l => (y _ _).mp (f t l))
    unfold send at g
    rw [a,v,pred_s] at g
    exact ⟨_,g⟩
  rintro ⟨w,g⟩
  refine ⟨cp (Cyl r m) (cp (Cyl s m) w),.inr ⟨sn _,?_⟩⟩
  have a (r : Real M) (t : N M) (l : t < m) : bit r t = look (Cyl r m) t :=
    (look_tab (bitIn _) l).symm
  simp only [lo_cp,hi_cp,send,canon_eq r m _ (a r),canon_eq s m _ (a s),pred_s]
  exact ⟨fun t l => (x _ _).mpr (a _ t l),fun t l => (y _ _).mpr (a _ t l),g⟩

end Search

end IU863.Labels
end
