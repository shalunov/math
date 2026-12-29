import RR.ModelPost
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

variable {p : Op M} {t : N M}
theorem record_mono (h : ∀ i, Mask t i → Mask s i) :
    ∀ i, bit (record t) i = 1 → bit (record s) i = 1 :=
  fun i v => (record_spec _ _).mpr (h i ((record_spec _ _).mp v))

theorem combine (u : Post p t) (v : Post p s) :
    ∃ z, Post p z ∧ (∀ i, Mask t i → Mask z i) ∧ (∀ i, Mask s i → Mask z i) := by
  obtain ⟨z,r⟩ := mask_of_pred (P:=fun i => Mask t i ∨ Mask s i)
    (fun i => (maskD (Num.const t) i).or (maskD (Num.const s) i))
    ⟨plus (lo t) (lo s),fun _ e =>
      e.elim (fun q => tll q.1 (leP _ _)) (fun q => tll q.1 (leQ _ _))⟩
  have a j (g : Mask t j) : Mask z j := (r _).mpr (.inl g)
  have b j (g : Mask s j) : Mask z j := (r _).mpr (.inr g)
  refine ⟨z,fun i h => ?_,a,b⟩
  exact ((r i).mp h).elim (fun g => mono p (record_mono a) (u i g))
    (fun g => mono p (record_mono b) (v i g))

theorem enlarge (u : Post p t) (v : bit (run p (record t)) i = 1) : Live p i := by
  obtain ⟨z,r⟩ := mask_of_pred (P:=fun j => Mask t j ∨ j = i)
    (fun j => (maskD (Num.const t) j).or (j.eq (Num.const i)))
    ⟨plus (lo t) (S i),fun _ e =>
      e.elim (fun q => tll q.1 (leP _ _)) (by rintro rfl;exact tll (next _) (leQ _ _))⟩
  have a j (g : Mask t j) : Mask z j := (r _).mpr (.inl g)
  refine ⟨z,fun j h => mono p (record_mono a) ?_,(r _).mpr (.inr rfl)⟩
  exact ((r _).mp h).elim (u j) (by rintro rfl;exact v)

theorem union_shows (h : Shows s (fixed p)) : ∃ t, Post p t ∧ Shows s (record t) := by
  have e (n : N M) : n ≤ lo s →
      ∃ t, Post p t ∧ ∀ j, j < n → Mask t (look s j) := by
    apply D.ind (r:=fun k => k ≤ lo s →
      ∃ t, Post p t ∧ ∀ j, j < k → Mask t (look s j)) _ _ _ n
    · let k := Num.norm (V.root M)
      apply D.imp (k.le (Num.const _))
      apply D.exN
      let t := Num.norm (V.last (base M))
      apply D.and (postD p t)
      apply D.allN
      let j := Num.norm (V.last (base M).up)
      exact (j.lt k.up.up).imp (maskD t.up ((Num.const _).look j))
    · exact fun _ => ⟨0,fun i u => (lt0 i (by have q := u.1; rwa [lo_zero] at q)).elim,
        fun i u => (lt0 i u).elim⟩
    intro j ih l
    obtain ⟨a,v,b⟩ := ih (ll (le_of_lt (next _)) l)
    obtain ⟨r,t,w⟩ := (fixed_spec _ _).mp (h j (Sle.mp l))
    obtain ⟨z,k,d,y⟩ := combine v t
    refine ⟨z,k,fun i u => ?_⟩
    rcases ltS.mp u with rfl|o
    · exact y _ w
    exact d _ (b i o)
  obtain ⟨t,v,r⟩ := e _ (refl _)
  exact ⟨t,v,fun j l => (record_spec _ _).mpr (r _ l)⟩

/-- A genuine c.e. fixed point of a positive enumeration list.
This need not be the least fixed point. -/
theorem run_fixed (p : Op M) : run p (fixed p) = fixed p := by
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,fixed_spec]
  constructor
  · intro v
    obtain ⟨w,l,u⟩ := (run_spec _ _ _).mp v
    obtain ⟨t,q,g⟩ := union_shows u
    exact enlarge q ((run_spec _ _ _).mpr ⟨w,l,g⟩)
  rintro ⟨t,g,l⟩
  exact mono _ (fun j h => (fixed_spec _ _).mpr ⟨t,g,(record_spec _ _).mp h⟩) (g i l)

end Listing
end RR.Internal
