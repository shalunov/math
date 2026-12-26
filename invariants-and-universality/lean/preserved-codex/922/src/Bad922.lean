import Rank922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Compact

open TypicalConstantSelection (Tree Duo body Safe Realized trace2 Allowed Next RankIndex Rules
  Viable State Accept Grows decodeD decodeD_encode pr_decodeD cp_grows pr_query pr_cut pr_row)
open JPCube.Effective (Ar Fn RealVar)
open Encodable (encode)
open Computable

variable {α : Type} [Primcodable α] {T V : RealVar → Tree}

def traceAt (b : X) : Tree := fun a => b (encode a) = 1

def fault (U N : Tree) (b : X) (m : ℕ) (x w : X) (z : ℕ → X) (a : Duo) :=
  traceAt b ([],[]) ∧ (traceAt b a → ∀ i : ℕ,
    let p := trace2 x w (i+1)
    let y := z (pair i 0)
    let v := z (pair i 1)
    let s := TypicalConstantSelection.query m p i
    Accept N m p i ∧
    (y,v) ∈ body (restricted U (traceAt b)) ∧
    pref y a.1.length = a.1 ∧ pref v a.2.length = a.2 ∧ pref y s.length = s)

noncomputable def counter (r : RealVar) := IU923.tape 4 r 0
noncomputable def path (r : RealVar) (i : ℕ) := IU923.tape (i+5) r

theorem pathFn : Fn (fun r (p : ℕ × ℕ) => pref (path r p.1) p.2) := by
  simp only [path,pref_word]
  exact IU923.Basis.witness_word_fn.sub
    ((Primrec.nat_add.to_comp.comp fst (const 4)).pair snd)

theorem faultAr (ht : Ar T) (hv : Ar V) :
    Ar (fun r => fault (T r) (V r) (IU923.tape 1 r) (counter r)
      (IU923.tape 2 r) (IU923.tape 3 r) (path r)) := by
  have b : Ar (fun r => traceAt (IU923.tape 1 r)) :=
    ((IU923.tape_fn 1).sub Computable.encode).eq (.lift (const 1))
  have l : Ar (fun r => restricted (T r) (traceAt (IU923.tape 1 r))) := ht.conj b
  have m : Fn (fun r (_ : Duo × ℕ) => counter r) := (IU923.tape_fn 4).sub (const 0)
  have d : Fn (fun r (p : Duo × ℕ) =>
      trace2 (IU923.tape 2 r) (IU923.tape 3 r) (p.2+1)) :=
    ((pref_fn 2).sub (succ.comp snd)).pair ((pref_fn 3).sub (succ.comp snd))
  have j := m.pair (d.pair (.lift snd))
  have q := j.map (pr_query Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).to_comp
  have c (k : ℕ) : Computable (fun p : Duo × ℕ => pair p.2 k) :=
    Primrec₂.natPair.to_comp.comp snd (const _)
  have f (k : ℕ) {s : RealVar → Duo × ℕ → S} (hs : Fn s) :
      Ar (fun r p => pref (path r (pair p.2 k)) (s r p).length = s r p) :=
    (pathFn.comp ((Fn.lift (c k)).pair (hs.map list_length))).eq hs
  unfold fault
  apply (b.sub (const ([],[]))).conj
  apply b.imp
  apply Ar.all
  apply (j.subst (acceptAr hv)).conj
  apply Ar.conj
  · change Ar (fun r (p : Duo × ℕ) => ∀ n,
      restricted (T r) (traceAt (IU923.tape 1 r))
        (pref (path r (pair p.2 0)) n,pref (path r (pair p.2 1)) n))
    apply Ar.all
    exact ((pathFn.sub (((c 0).comp fst).pair snd)).pair
      (pathFn.sub (((c 1).comp fst).pair snd))).subst l
  exact (f 0 (.lift (fst.comp fst))).conj
    ((f 1 (.lift (snd.comp fst))).conj (f 0 q))

theorem fault_iff (U N : Tree) (b : X) (a : Duo) :
    (∃ m x w z, fault U N b m x w z a) ↔ traceAt b ([],[]) ∧
    (traceAt b a → ¬Safe N (Realized (restricted U (traceAt b)) a.1 a.2)) := by
  constructor
  · rintro ⟨m,x,w,z,h,g⟩
    exact ⟨h,fun p f => f m x w (fun i => ⟨(g p i).1,_,_,(g p i).2⟩)⟩
  rintro ⟨h,g⟩
  by_cases e : traceAt b a
  · have ng := g e
    unfold Safe at ng
    obtain ⟨m,hm⟩ := not_forall.mp ng
    obtain ⟨x,hx⟩ := not_forall.mp hm
    obtain ⟨w,hw⟩ := not_forall.mp hx
    have ok := not_not.mp hw
    choose y v hy using fun i => (ok i).2
    refine ⟨m,x,w,fun k => if k.unpair.2 = 0 then y k.unpair.1 else v k.unpair.1,
      h,fun _ i => ⟨(ok i).1,?_⟩⟩
    simp only [unpair_pair,ite_true,one_ne_zero,ite_false]
    exact hy i
  exact ⟨0,id,id,fun _ => id,h,fun p => (e p).elim⟩

theorem fault_real (b u : X) (m : ℕ) (x w : X) (z : ℕ → X) :
    ∃ r, IU923.tape 0 r = u ∧ IU923.tape 1 r = b ∧ counter r = m ∧
      IU923.tape 2 r = x ∧ IU923.tape 3 r = w ∧ path r = z := by
  let f : ℕ → X
    | 0 => u
    | 1 => b
    | 2 => x
    | 3 => w
    | 4 => probe m
    | n+5 => z n
  obtain ⟨r,hr⟩ := IU923.tape_surj f
  exact ⟨r,hr 0,hr 1,congrFun (hr 4) 0,hr 2,hr 3,funext fun i => hr (i+5)⟩

theorem has_obstruction {U N : X → Tree} (hu : Ar (fun r => U (IU923.tape 0 r)))
    (hn : Ar (fun r => N (IU923.tape 0 r))) :
    IU923.proj id (fun x => obstruction (U x) (N x)) := by
  classical
  have h := project_all (pair_fn (IU923.tape_fn 1) (IU923.tape_fn 0)) (faultAr hu hn)
  have g := IU923.proj.exists_real (c := id)
    (h.comp (fun p : X × X => IU923.pairB p.1 p.2))
  refine g.congr (fun x => ?_)
  constructor
  · rintro ⟨b,e⟩
    have all (a : Duo) : ∃ m u w z, fault (U x) (N x) b m u w z a := by
      obtain ⟨r,er,fr⟩ := e a
      have eq (n : ℕ) := congrArg Nat.unpair (congrFun er n)
      simp only [IU923.pairB,unpair_pair,Prod.mk.injEq] at eq
      have e1 := funext fun n => (eq n).1
      have e0 := funext fun n => (eq n).2
      rw [e0,e1] at fr
      exact ⟨_,_,_,_,fr⟩
    exact ⟨traceAt b,((fault_iff _ _ _ _).mp (all ([],[]))).1,
      fun a => ((fault_iff _ _ _ _).mp (all a)).2⟩
  rintro ⟨H,h0,hH⟩
  let b := fun n => if H (decodeD n) then 1 else 0
  have eb : traceAt b = H := by
    funext a
    simp only [traceAt,b,decodeD_encode]
    simp
  refine ⟨b,fun a => ?_⟩
  obtain ⟨m,u,w,z,hf⟩ := (fault_iff (U x) (N x) b a).mpr (by rw [eb]; exact ⟨h0,hH a⟩)
  obtain ⟨r,hx,hb,hm,hu,hw,hz⟩ := fault_real b x m u w z
  refine ⟨r,?_,?_⟩
  · funext n
    rw [hb,hx]
    rfl
  rw [hx,hb,hm,hu,hw,hz]
  exact hf

end Compact
end IU922
