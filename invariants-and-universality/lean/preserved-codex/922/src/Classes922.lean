import Requirements922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Numerical

open JPCube.Effective (Ar Fn RealVar Sigma11)
open Encodable (encode)
open Computable

variable {α β : Type} [Primcodable α] [Primcodable β]

def Low (p : α → Prop) := ∃ P : RealVar → α → Prop, Ar P ∧ ∀ a, p a ↔ ∃ r, P r a

def High (p : α → Prop) := Low (fun a => ¬p a)

variable {p q : α → Prop} {f : β → α}

theorem Low.iff (hp : Low p) (e : ∀ x, p x ↔ q x) : Low q := by
  obtain ⟨P,h,g⟩ := hp
  exact ⟨P,h,fun x => (e x).symm.trans (g x)⟩

theorem High.iff (hp : High p) (e : ∀ x, p x ↔ q x) : High q :=
  Low.iff hp (fun x => not_congr (e x))

theorem Low.sub (hp : Low p) (hf : Computable f) : Low (fun x => p (f x)) := by
  obtain ⟨P,h,g⟩ := hp
  exact ⟨_,h.sub hf,fun x => g _⟩

theorem High.sub (hp : High p) (hf : Computable f) : High (fun x => p (f x)) :=
  Low.sub (p := fun x => ¬p x) hp hf

theorem Low.atom (h : ComputablePred p) : Low p :=
  ⟨_,Ar.atom h,fun _ => ⟨fun a => ⟨fun _ => False,a⟩,fun ⟨_,a⟩ => a⟩⟩

theorem High.atom (h : ComputablePred p) : High p := Low.atom h.not

theorem Low.and (hp : Low p) (hq : Low q) : Low (fun x => p x ∧ q x) := by
  obtain ⟨P,h,g⟩ := hp
  obtain ⟨Q,k,u⟩ := hq
  refine ⟨_,((ar_slice h).sub ((const 0).pair Computable.id)).conj
    ((ar_slice k).sub ((const 1).pair Computable.id)),fun a => ?_⟩
  simp only [g,u,id_eq]
  constructor
  · rintro ⟨⟨s,a⟩,⟨t,b⟩⟩
    obtain ⟨r,_,e,d⟩ := supply 0 s t
    exact ⟨r,by rw [e,d]; exact ⟨a,b⟩⟩
  exact fun ⟨_,a,b⟩ => ⟨⟨_,a⟩,⟨_,b⟩⟩

theorem Low.or (hp : Low p) (hq : Low q) : Low (fun x => p x ∨ q x) := by
  obtain ⟨P,h,g⟩ := hp
  obtain ⟨Q,k,u⟩ := hq
  exact ⟨_,h.disj k,fun a => by simp only [g,u,exists_or]⟩

theorem High.and (hp : High p) (hq : High q) : High (fun x => p x ∧ q x) :=
  (Low.or hp hq).iff fun _ => not_and_or.symm

theorem High.or (hp : High p) (hq : High q) : High (fun x => p x ∨ q x) :=
  (Low.and hp hq).iff fun _ => not_or.symm

theorem Low.neg (hp : Low p) : High (fun x => ¬p x) :=
  hp.iff (fun _ => not_not.symm)

theorem High.neg (hp : High p) : Low (fun x => ¬p x) := hp

theorem High.imp (hp : Low p) (hq : High q) : High (fun x => p x → q x) :=
  (hp.and hq.neg).iff (fun _ => not_imp.symm)

theorem Low.ex {s : α → β → Prop} (hs : Low (fun z : α × β => s z.1 z.2)) :
    Low (fun x => ∃ y, s x y) := by
  obtain ⟨P,h,g⟩ := hs
  refine ⟨_,Ar.ex (p := fun r x y => P r (x,y)) h,fun x => ?_⟩
  exact (exists_congr fun y => g (x,y)).trans exists_comm

theorem Low.all {s : α → β → Prop} (hs : Low (fun z : α × β => s z.1 z.2)) :
    Low (fun x => ∀ y, s x y) := by
  obtain ⟨P,h,g⟩ := hs
  have f : Ar (fun r x => ∀ y, P (slice r (encode y)) (x,y)) :=
    Ar.all ((ar_slice h).sub ((Computable.encode.comp snd).pair Computable.id))
  refine ⟨_,f,fun x => ?_⟩
  constructor
  · intro a
    choose u hu using fun y => (g (x,y)).mp (a y)
    let v := Function.extend encode u (fun _ _ => False)
    let r : RealVar := fun j => v (j.unpair.1 - 1) j.unpair.2
    have e (y : β) : slice r (encode y) = u y := by
      funext i
      simp [slice,r,v,Encodable.encode_injective.extend_apply]
    exact ⟨r,fun y => by rw [e]; exact hu y⟩
  exact fun ⟨r,a⟩ y => (g (x,y)).mpr ⟨_,a y⟩

theorem High.ex {s : α → β → Prop} (hs : High (fun z : α × β => s z.1 z.2)) :
    High (fun x => ∃ y, s x y) :=
  (Low.all (s := fun x y => ¬s x y) hs.neg).iff fun _ => not_exists.symm

theorem High.all {s : α → β → Prop} (hs : High (fun z : α × β => s z.1 z.2)) :
    High (fun x => ∀ y, s x y) :=
  (Low.ex (s := fun x y => ¬s x y) hs.neg).iff fun _ => not_forall.symm

theorem high_index {p : ℕ → Prop} : High p ↔ Indexed {i | p i} := by
  constructor
  · intro h
    obtain ⟨_,c,e⟩ := sigma_prefix (p := fun i => ¬p i) h
    exact ⟨_,c,e⟩
  rintro ⟨t,c,e⟩
  have a : Ar (fun r i => ∀ n, t (i,pref (IU923.tape 0 r) n)) :=
    Ar.all (((Fn.lift fst).pair ((pref_fn 0).sub snd)).subst (.atom c))
  refine ⟨_,a,fun i => (e i).trans ?_⟩
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨r,hr⟩ := IU923.tape_surj (fun _ => z)
    exact ⟨r,by rw [hr 0]; exact hz⟩
  exact fun ⟨_,h⟩ => ⟨_,h⟩

end Numerical
end IU922
