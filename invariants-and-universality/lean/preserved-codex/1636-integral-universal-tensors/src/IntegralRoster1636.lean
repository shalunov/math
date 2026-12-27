import IntegralCode1636

/-! Construct both rosters from the existing named list of streams,
including the nested output roster, on the identical Boolean algebra. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1631 IU1632 IU1645 Cardinal
open scoped Classical
variable {A M J : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] {p : A}

def transport {I : Type} (f : I → J) (x : Index A I) := x.mix fun i => Test.atom (f i)

theorem transAt {I : Type} (f : I → J) {x : Index A I} {i : I} (h : p ≤ x.piece i) :
    p ≤ (transport f x).piece (f i) := by
  rw [← Test.atom_at];exact h.trans (x.mix_at _ i)

theorem streamList (h : Steps.Streams A) :
    ∃ f : V → Row A, ∀ x : Row A, (⊤ : A) ≤ ⨆ i, ⨅ n, (x n).agree (f i n) := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp small
  let d := Function.invFun e
  have de : Function.LeftInverse d e := Function.leftInverse_invFun e.injective
  obtain ⟨u,hu⟩ := h
  refine ⟨fun i n => transport d (u i n),fun x => ?_⟩
  refine (hu (fun n => transport e (x n))).ge.trans (iSup_mono fun i => iInf_mono fun n => ?_)
  refine local_order fun p hp ht => ?_
  obtain ⟨q,hq,hqp,j,hj⟩ := decideAt (x n) hp
  have he := transAt d (atOf (hqp.trans ht) (transAt e hj))
  rw [de j] at he
  exact ⟨q,hq,hqp,agreeOf hj he⟩

theorem rosters (h : Steps.Streams A) :
    Nonempty (Code (inner A)) ∧ Nonempty (Code (outer A)) := by
  obtain ⟨f,hf⟩ := streamList h
  constructor
  · exact ⟨f,fun x => (hf x).trans (iSup_mono fun i => late 0 fun n _ => iInf_le _ n)⟩
  · refine ⟨fun i m n => f i (Nat.pairEquiv (m,n)),fun x => ?_⟩
    let y : Row A := fun k => x (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2
    refine (hf y).trans (iSup_mono fun i => late 0 fun m _ => late 0 fun n _ => ?_)
    have e := iInf_le (fun k => (y k).agree (f i k)) (Nat.pairEquiv (m,n))
    simpa only [y,Equiv.symm_apply_apply] using! e

variable {G : GroupName A lam} {h : G.abelian ⊤} {T : Space A M}

def Sec.extend (h : G.abelian ⊤) (x : Pt A) : Sec h :=
  ⟨Pad.cut (G.carrier x) x G.unit,Pad.split (G.carrier x)
    (h.1.ext _ le_top _ _ inf_le_right (rev (inf_le_right.trans (Pad.cut_on ..))))
    (h.1.ext _ le_top _ _ (le_top.trans h.1.unit_mem) (rev (inf_le_right.trans (Pad.cut_off ..))))⟩

theorem Sec.extends_at {x : Pt A} (h : G.abelian ⊤) (hx : G.has p x) :
    p ≤ (extend h x).val.agree x := hx.trans (Pad.cut_on ..)

namespace Map
variable (f : Map (secSpace h) T) (C : Code T)
def label (x : Pt A) := C.enc (f.run (Sec.extend h x))

theorem labelAt {x : Pt A} {y : Sec h} (hx : G.has p x) (he : p ≤ x.agree y.val) :
    p ≤ (f.label C x).agree (C.enc (f.run y)) :=
  C.exact_code.mpr (f.faithful.mp (Test.trans (Sec.extends_at h hx) he))

theorem embeds : G.embedsBy C.group ⊤ (f.label C) := by
  refine ⟨fun _ _ _ _ => C.mem _,?_,?_,?_⟩
  · intro q _ x y hx hy
    have ex := Sec.extends_at h hx
    have ey := Sec.extends_at h hy
    rw [label,label,C.exact_code,← f.faithful]
    exact ⟨fun e => Test.trans ex (Test.trans e (Sec.rev ey)),
      fun e => Test.trans (Sec.rev ex) (Test.trans e ey)⟩
  · intro q _ x y hx hy
    have e : q ≤ (G.mul x y).agree (Sec.extend h x + Sec.extend h y).val :=
      h.1.mul_congr _ le_top _ _ _ _ hx hy (Sec.rev (Sec.extends_at h hx)) (Sec.rev (Sec.extends_at h hy))
    exact Test.trans (f.labelAt C (h.1.mul_mem q le_top _ _ hx hy) e)
      (C.exact_code.mpr (T.trans (f.add _ _) (T.symm (T.add (C.read _) (C.read _)))))
  · exact Test.trans (f.labelAt C (y := 0) h.1.unit_mem (Index.agree_self _).ge)
      (C.exact_code.mpr f.zero)
end Map
end IU.Model1636.Integral
