import RR.ModelDensity
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Reading
variable {a r' : Real M} {U : Real M} {b t d L : N M} {P Q : Real M → Prop}

variable {mode : Bool}

open Listing Computes
variable {R : Real M}

def Trigger (R : Real M) (i m : N M) (x : Real M) :=
  bit R (cp i (Cyl x m)) = 1
def Accept (R : Real M) (i : N M) (x : Real M) := ∃ m, Trigger R i m x

theorem triggerD (R : Real M) {z : Γ → Real M} {f g : Γ → N M} (i : Num A f)
    (m : Num A g) (a : RV A z) : D A (fun t => Trigger R (f t) (g t) (z t)) :=
  (bitD (RV.const R) (i.cp (cylD a m))).eq (Num.const _)
theorem triggerL (R : Real M) (i m : N M) : Local m (Trigger R i m) :=
  fun _ _ h v => by rw [Trigger,← cyl_eq h];exact v
theorem acceptD (R : Real M) : ChoiceDef M (Accept R) := by
  intro Γ A i x p v
  apply D.exN
  exact triggerD R p.up (Num.norm (V.last _)) v.up

def req (p j : N M) :=
  if j = lo (hi p) then ev p else S (ev (cp j (bit (sample (hi p)) j)))
def asks (p : N M) := tab (S (lo (hi p))) (req p)

theorem reqPC (M : Model.{u}) :
    Computes (Null M) (fun z => req (lo z) (hi z)) := by
  have d := ident.right.pair (samplePC (o:=Null M) ident.left.right ident.right)
  exact (Check.eq ident.right ident.left.right.left).choose
    (ident.left.add ident.left) (d.add d).succ

def decode (M : Model.{u}) : Op M where
  live p := Level (lo (hi p)) (hi p)
  test := levelPC ident.right.left ident.right
  need := asks
  asks := Computes.tab (r:=req) ident.right.left.succ (reqPC M)

theorem req_in (p : N M) : Inside (req p) := by
  have h := (reqPC M).ap ((kon p).pair ident)
  simpa only [lo_cp,hi_cp] using h.1

theorem shows_iff (R a : Real M) (i w : N M) :
    Shows (asks (cp i w)) (join R (graph a)) ↔
      bit R (cp i w) = 1 ∧ Agree a (sample w) (lo w) := by
  unfold Shows
  rw [show lo (asks (cp i w)) = S (lo w) by rw [asks,lo_tab,hi_cp]]
  have q (j : N M) (t : j < lo w) :
      bit (join R (graph a)) (look (asks (cp i w)) j) = 1 ↔
        bit a j = bit (sample w) j := by
    have u : j < S (lo (hi (cp i w))) := by rw [hi_cp];exact ltS.mpr (le_of_lt t)
    rw [asks,look_tab (req_in _) u,req,hi_cp,ite_eq_right (ne_of_lt t),ev,
      (join_spec R (graph a) _).2,graph_pair]
  have v : bit (join R (graph a)) (look (asks (cp i w)) (lo w)) = bit R (cp i w) := by
    have u : lo w < S (lo (hi (cp i w))) := by rw [hi_cp];exact next _
    rw [asks,look_tab (req_in _) u,req,hi_cp,ite_eq_left rfl,ev,(join_spec R (graph a) _).1]
  constructor
  · intro h
    exact ⟨v.symm.trans (h _ (next _)),fun j t => (q j t).mp (h j (ltS.mpr (le_of_lt t)))⟩
  rintro ⟨l,r⟩ j t
  rcases ltS.mp t with rfl | e
  · exact v.trans l
  exact (q j e).mpr (r j e)

theorem decode_spec (R a : Real M) (i : N M) :
    bit (run (decode M) (join R (graph a))) i = 1 ↔ Accept R i a := by
  rw [run_spec]
  simp only [Hits,Fires,decode,hi_cp,shows_iff]
  constructor
  · rintro ⟨w,l,q,t⟩
    exact ⟨lo w,by rw [Trigger,cyl_eq t,← (level_iff _ _).mp l];exact q⟩
  rintro ⟨m,t⟩
  refine ⟨Cyl a m,?_,t,?_⟩
  · rw [Cyl,lo_tab]; exact ⟨a,rfl⟩
  rw [Cyl,lo_tab];exact agreeCyl (sample_mem _)

end Reading
end RR.Internal
