import IU883Label
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

variable {P Q : Event M} {U V' : Real M → Real M}

theorem Borel.equiv (h : Borel P) (k : Borel Q) : Borel (fun i x => P i x ↔ Q i x) := by
  apply ((h.and k).or (h.neg.and k.neg)).congr
  intro i x; by_cases t' : P i x <;> simp [t']

theorem input_eval (e : Form) (c : Real M) :
    Borel (fun i x => Eval e c i (evenPart x)) := by
  induction e generalizing c with
  | basic =>
    apply Borel.basic
    · intro Δ B j z l' y'; exact eval_def _ c l' (Causal.ev_part y')
    · rintro i x ⟨w',b',t'⟩
      exact ⟨ev (lo w'),fun _ u => ⟨_,b',Causal.cyl_transfer t' (Causal.split_close u).1⟩⟩
  | neg e h => exact (h c).neg
  | meet e f h k => exact (h (evenPart c)).and (k (oddPart c))
  | union e h => exact (h c).any

theorem Borel.input (h : Borel P) : Borel (fun i x => P i (evenPart x)) := by
  obtain ⟨e,c,t'⟩ := h
  exact (input_eval e c).congr fun _ _ => (t' _ _).symm

theorem Borel.every (h : Borel P) : Borel (fun _ x => ∀ j, P j x) := by
  apply h.right.all.congr; intro i x; simp only [hi_cp]

theorem equal_output (h : BitCode U) (d : BitCode V') :
    Borel (fun _ x => U (evenPart x) = V' x) := by
  unfold BitCode at h d
  apply (h.input.equiv d).every.congr
  exact fun _ _ => ⟨Real.by_mem,fun e i => by rw [e]⟩

theorem split_codes (M : Model.{u}) :
    BitCode (fun x : Real M => evenPart (oddPart x)) ∧
    BitCode (fun x : Real M => oddPart (oddPart x)) := by
  constructor
  · apply Borel.basic
    · intro Δ B j z i' x'
      exact i'.v.mem (Causal.ev_part (Causal.od_part x')).v
    · intro i x a'
      refine ⟨ev (ev (S i)),fun y t' => ?_⟩
      have e := (Causal.split_close (Causal.split_close t').2).1 i (next i)
      rwa [bit_test,← e,← bit_test]
  · apply Borel.basic
    · intro Δ B j z i' x'
      exact i'.v.mem (Causal.od_part (Causal.od_part x')).v
    · intro i x a'
      refine ⟨ev (ev (S i)),fun y t' => ?_⟩
      have e := (Causal.split_close (Causal.split_close t').2).2 i (next i)
      rwa [bit_test,← e,← bit_test]

/-- Code the graph as the subset of Cantor space in the coordinates
w, y, z of join w (join y z), using actual membership in H. -/
def GraphBorel (M : Model.{u}) (H : M.obj) := Borel (fun _ t =>
  M.mem (M.ordered (evenPart t).v
    (M.ordered (evenPart (oddPart t)).v (oddPart (oddPart t)).v)) H : Event M)

theorem graph_borel {H : M.obj} (e : PairGraph M H U V') (h : BitCode U) (k : BitCode V') :
    GraphBorel M H := by
  obtain ⟨a',b'⟩ := split_codes M
  apply ((equal_output h a').and (equal_output k b')).congr
  intro i x
  rw [e.1]
  constructor
  · rintro ⟨p',q'⟩; exact ⟨evenPart x,by rw [p',q']⟩
  · rintro ⟨w',r⟩
    obtain ⟨p',q'⟩ := op_inj r
    obtain ⟨f',g'⟩ := op_inj q'
    rw [Real.ext p']
    exact ⟨Real.ext f'.symm,Real.ext g'.symm⟩

theorem BitCode.words (h : BitCode U) :
    Borel (fun i x => Cylinder i (U x)) := by
  unfold BitCode at h
  have l : Borel (fun (t : N M) _ => hi t < lo (lo t)) := by
    apply Borel.basic
    · intro Δ B j z i' _; exact i'.hi.lt i'.lo.lo
    · exact fun _ _ t => ⟨0,fun _ _ => t⟩
  have b' : Borel (fun (t : N M) _ => bool (look (lo t) (hi t)) = 1) := by
    apply Borel.basic
    · intro Δ B j z i' _; exact (i'.lo.look i'.hi).bool.eq (Num.const 1)
    · exact fun _ _ t => ⟨0,fun _ _ => t⟩
  apply (l.neg.or (h.right.equiv b')).all.congr
  intro i x
  simp only [Cylinder,lo_cp,hi_cp,bit_test]
  apply forall_congr'
  intro j
  by_cases t' : j < lo i
  · rcases Causal.binary (U x) j with a'|a' <;>
      by_cases c : look i j = 0 <;> simp [t',a',IU823FO.bool,c,nz,Ne.symm nz]
  · simp [t']

def Rectangles (U V' : Real M → Real M) :=
  Borel (fun i x => Cylinder (lo i) (U x) ∧ Cylinder (hi i) (V' x))

theorem rectangles (h : BitCode U) (k : BitCode V') : Rectangles U V' :=
  h.words.left.and k.words.right

end IU883.Global
