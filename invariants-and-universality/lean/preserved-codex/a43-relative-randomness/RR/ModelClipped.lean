import RR.ModelExhaust
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {U W₀ : Real M → Prop} {t b : N M}

namespace Rays
variable (r : Rays M)

def clip (s n : N M) (x : Real M) :=
  tape (fun i => if i < n ∧ r.f s i < n then bit x (r.f s i) else bit x i)

theorem clipD {X : Γ → Real M} (s n : N M) (x : RV A X) :
    RV A (fun z => r.clip s n (X z)) :=
  let i := Num.norm (V.last A)
  let y := r.defn (Num.const s) i
  FnV.tape (Num.cond ((i.lt (Num.const _)).and (y.lt (Num.const _))) (bitD x.up y) (bitD x.up i))

theorem clip_bit (s n : N M) (x : Real M) (i : N M) :
    bit (r.clip s n x) i = if i < n ∧ r.f s i < n then bit x (r.f s i) else bit x i := by
  let j := Num.norm (V.root M)
  let y := r.defn (Num.const s) j
  have h : Inside (fun i => if i < n ∧ r.f s i < n then bit x (r.f s i) else bit x i) :=
    graph_exists (Num.cond ((j.lt (Num.const _)).and (y.lt (Num.const _)))
      (bitD (RV.const _) y) (bitD (RV.const _) j))
  rw [clip,h.bit_tape]
  split <;> rw [bit_bool]

theorem clip_inv (s n : N M) (x : Real M) : r.clip s n (r.clip s n x) = x := by
  apply Real.by_bit
  intro i
  rw [r.clip_bit]
  split
  next h => rw [r.clip_bit,r.inv,ite_eq_left (And.intro h.2 h.1)]
  next h => rw [r.clip_bit,ite_eq_right h]

theorem clip_agree (s : N M) (t : Agree x y n) :
    Agree (r.clip s n x) (r.clip s n y) n := by
  intro i h
  rw [r.clip_bit,r.clip_bit]
  split
  next e => exact t _ e.2
  exact t _ h

theorem clip_sample (s n : N M) (x : Real M) :
    Cyl (r.clip s n (sample (Cyl x n))) n = Cyl (r.clip s n x) n :=
  (cyl_eq (r.clip_agree s (agreeCyl (sample_mem _)))).symm

theorem clip_le (s n : N M) (u : Region M U) (v : Region M W₀)
    (t : ∀ x, U x → W₀ (r.clip s n x)) : size U n ≤ size W₀ n := by
  let F := fun z => Cyl (r.clip s n (sample z)) n
  have h : Inside F := graph_exists (cylD (r.clipD s n
    (sampleD (Num.norm (V.root M)))) (Num.const n))
  apply (size_card u n).le (size_card v n) h
  · rintro _ ⟨x,rfl,l⟩
    exact ⟨_,r.clip_sample _ _ _,t x l⟩
  rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩ e
  unfold F at e
  rw [r.clip_sample,r.clip_sample] at e
  have a := congrArg F e
  unfold F at a
  rwa [r.clip_sample,r.clip_sample,r.clip_inv,r.clip_inv] at a

def Reaches (s k n : N M) := k ≤ n ∧ ∀ i, i < k → r.f s i < n

theorem reaches_all (m k : N M) : ∃ n, ∀ s, s < m → r.Reaches s k n := by
  obtain ⟨l,h⟩ := r.modulus m k
  exact ⟨plus k l,fun s b => ⟨leP _ _,fun i t => tll (h s b i t) (leQ _ _)⟩⟩

theorem clip_prefix (h : r.Reaches s k n) (x : Real M) :
    Agree (r.clip s n x) (r.act s x) k := by
  intro i u
  rw [r.clip_bit,r.rule,ite_eq_left (And.intro (tll u h.1) (h.2 i u))]

theorem pre_local (h : r.Reaches s k n) (l : Local k U) :
    Local n (fun x => U (r.act s x)) := by
  intro x y e
  apply l
  intro i t
  rw [r.rule,r.rule]
  exact e _ (h.2 _ t)

theorem preserve (h : r.Reaches s k n) (u : Region M U) (l : Local k U) :
    size (fun x => U (r.act s x)) n = size U n := by
  have v : Region M (fun x => U (r.act s x)) := fun x => u (r.actD (Num.const _) x)
  apply anti
  · exact r.clip_le s n v u (fun x => l _ _ (fun _ t => (r.clip_prefix h x _ t).symm))
  apply r.clip_le s n u v
  intro x t
  apply l _ _ _ t
  have d := r.clip_prefix h (r.clip s n x)
  rwa [r.clip_inv] at d

theorem preserve_thin (s : N M) (u : Region M U) (l : Local k U) (h : Thin U b) :
    Thin (fun x => U (r.act s x)) b := by
  obtain ⟨n,v⟩ := r.reaches_all (S s) k
  have d := v s (next _)
  apply Reading.clopen_thin (P:=fun x => U (r.act s x)) (fun x => u (r.actD (Num.const _) x)) (r.pre_local d l)
  rw [r.preserve d u l]
  exact clopen_price u (l.upward d.1) h

end Rays

end Shift
end Lottery
end Listing
end RR.Internal
