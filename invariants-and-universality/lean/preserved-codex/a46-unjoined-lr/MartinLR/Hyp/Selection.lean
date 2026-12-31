import RR.ModelCone
import RR.ModelVerify
import YuProgram
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

def Cof (P : Real M → Prop) := ∀ z, ∃ y, TLe z y ∧ P y

def push (v : Real M) (n : N M) := if n = 0 then 0 else bit v (pred n)
def rest (p : Fn M) := tape (fun n => p (S n))
def play (s : Fn M) (v : Real M) := witness (runII s (push v))

theorem pushD (h : RV A X) : FnV A (fun z => push (X z)) :=
  let n := Num.norm (V.last A)
  Num.cond (n.eq (Num.const 0)) (Num.const _) (bitD h.up n.pred)

theorem pushIn (x : Real M) : Inside (push x) :=
  (pushD (A:=base M) (RV.const x)).internal M.empty

theorem restD (h : FnV A F) : RV A (fun z => rest (F z)) :=
  FnV.tape (h.up.call (Num.norm (V.last A)).s)

theorem playD (h : Inside s) (d : RV A X) :
    RV A (fun z => play s (X z)) := (runIID h (pushD d)).response.tape

theorem rest_push (x : Real M) : rest (push x) = x := by
  have h : (fun n => push x (S n)) = bit x := by
    funext i
    simp only [push,sn,ite_false,pred_s]
  rw [rest,h,tape_id]

/-- A single game fixes the program number at the first response. The
dummy initial input takes care of the first bit without a countable union. -/
theorem select (ad : AD M) (P : Real M → N M → Prop)
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {X : Γ → Real M} {I : Γ → N M},
      RV A X → Num A I → D A (fun z => P (X z) (I z)))
    (cof : Cof (fun y => ∃ e, P y e)) :
    ∃ s : Fn M, Inside s ∧ ∃ e, ∀ v, TLe v (play s v) ∧ P (play s v) e := by
  let Q := fun (p q : Fn M) => ¬(TLe (rest p) (witness q) ∧ P (witness q) (lo (q 0)))
  have pd : PayDef M Q := by
    intro Γ A f g h k
    let u := FnV.rd k
    let v := u.response.tape
    exact ((D.TLe (restD (FnV.rd h)) v).and (d v (u.call (Num.const 0)).lo)).neg
  rcases determine ad pd with ⟨s,hs,w⟩ | ⟨s,hs,w⟩
  · obtain ⟨y,l,e,a⟩ := cof (code s)
    let q := fun i => cp e (bit y i)
    have cq : Computes (bit y) q := (kon _).pair (Computes.self (bitIn y))
    have wh : witness q = y := by
      have he : IU823FO.response q = bit y := funext fun _ => hi_cp _ _
      rw [witness,he,tape_id]
    have u := w _ _ (runI_in hs cq.1) cq.1 (playsI hs cq.1)
    unfold Q at u
    rw [wh,show lo (q 0) = e from lo_cp _ _] at u
    exact (u ⟨tape_le ((computeRunI (codeRead hs l) cq).ap ident.succ),a⟩).elim
  refine ⟨s,hs,lo (s (cp (cp 0 0) 0)),fun v => ?_⟩
  have f := pushIn v
  have u := not_not.mp (w _ _ f (runII_in hs f) (playsII hs f))
  have he : runII s (push v) 0 = s (cp (cp 0 0) 0) := by
    unfold runII stateII moveII
    rw [iter_zero _ (stII hs f),show push v 0 = 0 by simp [push]]
  rw [rest_push,he] at u
  exact u

theorem continuous (hs : Inside s) (a : Agree x y n) : Agree (play s x) (play s y) n := by
  intro i hi
  have l := runII_in hs (pushIn x)
  have r := runII_in hs (pushIn y)
  rw [play,play,witness,witness,l.response.bit_tape,r.response.bit_tape,IU823FO.response,IU823FO.response]
  have h : Prefix (push x) (push y) (S i) := by
    intro j q
    rcases casesN j with rfl|⟨j,rfl⟩
    · simp [push]
    simp only [push,sn,ite_false,pred_s]
    exact a j (trans (ss.mp q) hi)
  rw [II_causal hs (pushIn x) (pushIn y) h]

theorem output_continuous (hs : Inside s) {R : Real M → Real M}
    (p : ∀ v, Finite.Implements (play s v) e (bit (R v))) (v : Real M) (i : N M) :
    ∃ n, ∀ u, Agree v u n → bit (R v) i = bit (R u) i := by
  obtain ⟨t,h,r⟩ := (p v).gives i
  exact ⟨lo t,fun u a => ((p u).read (RR.Internal.Listing.verified_local
    (continuous hs a) h) r).symm⟩

end MartinLR.Hyp
