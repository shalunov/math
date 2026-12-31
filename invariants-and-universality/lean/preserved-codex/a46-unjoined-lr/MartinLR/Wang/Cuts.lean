import MartinLR.Wang.Present
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Wang
open MartinLR.Hyp RR.Internal
open IU8114.Finite
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {o a z : Real M} {p q c d l h : Fn M} {u₁ u₂ : N M}
variable {B C L : Γ → N M} {Z : Γ → Real M}
open Computes

/-- An initial segment can be supplied by any real in the model.
There is no computability premise on this particular presentation. -/
def Segment (o D : Real M) :=
  ∀ i j, bit D i = 1 → Lt o j i → bit D j = 1

def restrict (D a : Real M) :=
  pack (fun k => bit D (lo k) = 1 ∧ bit a k = 1)

theorem restriction (D a : Real M) (k : N M) :
    bit (restrict D a) k = 1 ↔ bit D (lo k) = 1 ∧ bit a k = 1 :=
  pack_iff (P:=fun k => bit D (lo k) = 1 ∧ bit a k = 1)
    (fun j => ((bitD (RV.const _) j.lo).eq (Num.const _)).and
      ((bitD (RV.const _) j).eq (Num.const _))) k

theorem segment_cases (h : Full o) (d : Segment o b) :
    (∀ a, restrict b a = a) ∨ ∃ k, ∀ a, restrict b a = lower o a k := by
  by_cases v : ∀ i, bit b i = 1
  · exact .inl fun a => bit_ext (fun i => (restriction _ _ _).trans (and_iff_right (v _)))
  obtain ⟨j,r⟩ := not_forall.mp v
  obtain ⟨k,_,e,u⟩ := h.1.least (P:=fun i => bit b i ≠ 1)
    (fun i => ((bitD (RV.const _) i).eq (Num.const _)).neg) ⟨j,h.2.1 _,r⟩
  have p (i) : bit b i = 1 ↔ Lt o i k := by
    refine ⟨fun w => ?_,fun v => not_not.mp (u _ v)⟩
    have ne : i ≠ k := fun t => e (t ▸ w)
    exact (h.1.1.2.2.2 i k (h.2.1 _) (h.2.1 _) ne).resolve_right (fun l => e (d i k w l))
  exact .inr ⟨k,fun a => bit_ext fun i => by rw [restriction,p,lower_iff]⟩

theorem every_cut (h : Full o) (u : TLe o x)
    (m : Marks.RandomMark x (bits o) a) (D : Real M) (d : Segment o D) :
    degree (join x (restrict D a)) = degree (join x (restrict D (columns o x))) := by
  have l := mark_hierarchy h u m
  rcases segment_cases h d with q|⟨k,q⟩
  · rw [q,q];exact l.1
  rw [q,q];exact l.2 k

/-- The entire chosen ordering code and its double jump are read from
the input and the actual mark, uniformly as a single tape each. -/
theorem bound_read (v : Upper o x b) (e : degree (join x a) = degree (hierarchy o x)) :
    TLe b (join x a) ∧ TLe (jump (jump b)) (join x a) :=
  let p := ((degree_eq _ _).mp e).2
  ⟨v.2.1.trans p,v.2.2.trans p⟩

theorem all_marks (h : Full o) (v : Upper o x b) (m : Marks.RandomMark x (bits o) a) :
    TLe b (join x a) ∧ TLe (jump (jump b)) (join x a) :=
  bound_read v (mark_hierarchy h v.1 m).1

theorem marks_exist (h : Full o) (x : Real M) : ∃ a, Marks.RandomMark x (bits o) a := by
  have d := Marks.universal_effective x 0
  obtain ⟨a,m⟩ := Marks.minimum (bits_full h) d.region d.closed (Marks.survivor0 _)
  exact ⟨a,(Joint.test_exact _ _).mpr (fun t => m.1 (t 0)),_,d,m⟩

theorem determination {P : Real M → Prop} (h : Full o) (v : Marks.Minimum o P a)
    (q : Marks.Minimum o P b) : a = b :=
  Real.by_bit fun i => Marks.agree_through h (P:=P) (i:=i)
    ⟨v.1,fun j _ => v.2 j⟩ ⟨q.1,fun j _ => q.2 j⟩

theorem minimum_ordinary (P : Real M → Prop) (a : Real M) :
    Marks.Minimum (natural M) P a ↔
    P a ∧ ∀ b, P b → ∀ i, Agree a b i → bit a i = 1 → bit b i = 1 := by
  exact ⟨fun p => ⟨p.1,fun b t i e => p.2 i b t (fun j l => e j ((natLt j i).mp l))⟩,
    fun p => ⟨p.1,fun i b t e => p.2 b t i (fun j l => e j ((natLt j i).mpr l))⟩⟩

end MartinLR.Wang
